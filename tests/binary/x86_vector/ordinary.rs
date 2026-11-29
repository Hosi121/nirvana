//! Compare the ordinary lifter with the existing independent guard consumer.
use super::*;

#[test]
fn ordinary_vectors_keep_one_step_full_spans_and_atomic_faults() {
    let forms: &[&[u8]] = &[
        &[0x0f, 0x10, 0x07],
        &[0x0f, 0x11, 0x07],
        &[0x0f, 0x28, 0x07],
        &[0x0f, 0x29, 0x07],
        &[0x66, 0x0f, 0x6f, 0x07],
        &[0x66, 0x0f, 0x7f, 0x07],
        &[0xf3, 0x0f, 0x6f, 0x07],
        &[0xf3, 0x0f, 0x7f, 0x07],
        &[0xf3, 0x0f, 0x7e, 0x07],
        &[0x66, 0x0f, 0x6e, 0x07],
        &[0x66, 0x0f, 0x7e, 0x07],
        &[0x66, 0x48, 0x0f, 0x6e, 0x07],
        &[0x66, 0x48, 0x0f, 0x7e, 0x07],
        &[0x66, 0x0f, 0xd6, 0x07],
        &[0x66, 0x0f, 0xef, 0x07],
        &[0x0f, 0x57, 0x07],
        &[0x66, 0x0f, 0x6c, 0x07],
        &[0x66, 0x0f, 0x60, 0x07],
        &[0x66, 0x0f, 0x61, 0x07],
        &[0x66, 0x0f, 0x62, 0x07],
        &[0x66, 0x0f, 0x68, 0x07],
        &[0x66, 0x0f, 0x69, 0x07],
        &[0x66, 0x0f, 0x6a, 0x07],
        &[0x66, 0x0f, 0x6d, 0x07],
        &[0x0f, 0x16, 0x07],
        &[0x0f, 0x12, 0x07],
    ];
    for &bytes in forms {
        let decoded = x86::decode_vector_at(bytes, BASE).unwrap();
        let guard = decoded.memory.as_ref().unwrap();
        let mut code = bytes.to_vec();
        code.push(0xc3);
        let lifted = x86::lift(&code, BASE, BASE).unwrap();
        assert_eq!(lifted.register_count(), COUNT);
        assert_eq!(lifted.instructions().len(), 2);
        for length in 0..=32usize {
            for address in (BASE - 1..=BASE + 33).chain([u64::MAX]) {
                let mut input: Vec<_> = (0..COUNT)
                    .map(|r| 0xfedcba9876543210u64.wrapping_add(r as u64 * 17))
                    .collect();
                input[x86::RDI] = address;
                let memory: Vec<_> = (0..length).map(|n| (n * 29 + 7) as u8).collect();
                let actual = lifted.run_with_memory(&input, BASE, &memory, 1).unwrap();
                match guarded(&decoded, &input, BASE, &memory) {
                    Ok(expected) => {
                        assert_eq!(actual.status, RunStatus::Suspended);
                        assert_eq!(actual.state.registers, expected.registers);
                        assert_eq!(actual.state.memory, expected.memory);
                        assert_eq!(actual.state.instruction, Some(BASE + bytes.len() as u64));
                    }
                    Err(_) => {
                        let RunStatus::Fault(fault) = actual.status else {
                            panic!("{bytes:x?}/{length}/{address}")
                        };
                        assert_eq!(
                            (fault.address, fault.access, fault.width.bytes()),
                            (address, guard.access, guard.width as usize)
                        );
                        assert_eq!(actual.state.registers, input);
                        assert_eq!(actual.state.memory, memory);
                        assert_eq!(actual.state.instruction, Some(BASE));
                    }
                }
                assert_eq!(actual.state.trace, [BASE]);
                let zero = lifted.run_with_memory(&input, BASE, &memory, 0).unwrap();
                assert_eq!(zero.status, RunStatus::Suspended);
                assert_eq!(zero.state.registers, input);
                assert_eq!(zero.state.memory, memory);
                assert!(zero.state.trace.is_empty());
            }
        }
    }
}

#[test]
fn mixed_discovery_preserves_scalar_profiles_layout_and_flag_availability() {
    let scalar = [0xb8, 42, 0, 0, 0, 0xc3, 0x0f, 0x29, 0x07];
    assert_eq!(
        x86::lift(&scalar, 0, 0).unwrap().register_count(),
        x86::REGISTER_COUNT
    );
    // Entry flags stay unavailable across PXOR, rather than gaining XOR flags.
    let no_flags = [0x66, 0x0f, 0xef, 0xc0, 0x72, 0x01, 0xc3, 0xc3];
    assert!(matches!(
        x86::lift(&no_flags, 0, 0),
        Err(x86::LiftError::UndefinedFlags { .. })
    ));
    // Both a vector instruction and its scalar interior are decodable.
    let overlap = [0x31, 0xc0, 0x75, 0x01, 0x0f, 0x28, 0x07, 0xc3];
    let Err(x86::LiftError::Decode(error)) = x86::lift(&overlap, 0, 0) else {
        panic!("overlapping vector/scalar streams accepted")
    };
    assert!(error.reason.contains("overlap") || error.reason.contains("enters"));
    for bytes in [
        &[0x0f, 0x29][..],
        &[0x66, 0x48, 0x0f, 0x6e],
        &[0xc5, 0xf9, 0xef, 0xc0, 0xc3],
    ] {
        assert!(x86::lift(bytes, 0, 0).is_err());
    }
    // CMP defines CF; PXOR preserves it before the following conditional jump.
    let preserved = [
        0x48, 0x83, 0xf8, 0x01, 0x66, 0x0f, 0xef, 0xc0, 0x72, 0x06, 0xb8, 0, 0, 0, 0, 0xc3, 0xb8,
        1, 0, 0, 0, 0xc3,
    ];
    let program = x86::lift(&preserved, 0, 0).unwrap();
    for value in [0, 1, 2, u64::MAX] {
        let mut input = vec![0; COUNT];
        input[x86::RAX] = value;
        assert_eq!(
            program.execute(&input, 20).unwrap().value,
            u64::from(value < 1)
        );
    }
}
