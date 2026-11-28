use crate::support::memory_checks::{cases, guarded_store};
use nirvana::ir::{AccessKind, AccessSize, MemoryCheck, RunStatus};

#[test]
fn complete_spans_precede_every_register_and_memory_commit() {
    for alignment in [1, 16] {
        for access in [AccessKind::Read, AccessKind::Write] {
            let check = MemoryCheck::new(AccessSize::new(16).unwrap(), alignment, access).unwrap();
            let program = guarded_store(check);
            for size in 0..=40usize {
                for address in (4095..=4137u64).chain([u64::MAX]) {
                    let mut input: Vec<_> = (0..32).map(|i| 0xfedcba9876543210u64 + i).collect();
                    input[7] = address;
                    let memory: Vec<_> = (0..size).map(|i| (i * 29 + 7) as u8).collect();
                    let result = program.run_with_memory(&input, 4096, &memory, 1).unwrap();
                    let offset = i128::from(address) - 4096;
                    let valid = address % u64::from(alignment) == 0
                        && offset >= 0
                        && offset + 16 <= size as i128;
                    if valid {
                        assert_eq!(result.status, RunStatus::Returned(42));
                        let mut expected = memory;
                        let offset = offset as usize;
                        expected[offset..offset + 8]
                            .copy_from_slice(&0x1122334455667788u64.to_le_bytes());
                        expected[offset + 8..offset + 16]
                            .copy_from_slice(&0x99aabbccddeeff00u64.to_le_bytes());
                        assert_eq!(result.state.memory, expected);
                        input[0] = address;
                        assert_eq!(result.state.registers, input);
                    } else {
                        let RunStatus::Fault(fault) = result.status else {
                            panic!("{size}/{address}/{alignment}")
                        };
                        assert_eq!(
                            (fault.address, fault.access, fault.width.bytes()),
                            (address, access, 16)
                        );
                        assert_eq!(result.state.memory, memory);
                        assert_eq!(result.state.registers, input);
                    }
                    assert_eq!(result.state.trace, [4096]);
                }
            }
        }
    }
}

#[test]
fn middle_ir_retains_unused_checks_lazy_arms_and_first_fault_order() {
    for (name, program) in cases() {
        let middle = nirvana::middle_ir::Function::from_low(&program).unwrap();
        let lowered = middle.lower().unwrap();
        assert_eq!(lowered.instructions(), program.instructions());
        for address in [0, 4095, 4096, 4097, 4112, 4120, 4128, u64::MAX] {
            let mut input = vec![0; 32];
            input[7] = address;
            let memory: Vec<_> = (0..32).map(|i| (i * 29 + 7) as u8).collect();
            let a = program.run_with_memory(&input, 4096, &memory, 1).unwrap();
            let b = middle.run_with_memory(&input, 4096, &memory, 1).unwrap();
            assert_eq!(a, b, "{name}/{address}");
        }
    }
}
