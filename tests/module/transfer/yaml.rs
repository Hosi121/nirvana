use super::*;

#[derive(Default)]
struct Releases(Vec<u64>);
impl module_ir::Environment for Releases {
    fn call(
        &mut self,
        name: &str,
        context: &mut module_ir::ExternalContext<'_>,
    ) -> Result<(), Status> {
        assert_eq!(name, "free");
        let address = context.registers()[7];
        assert_ne!(address, 0);
        assert!(!self.0.contains(&address));
        self.0.push(address);
        context.return_bits(0);
        Ok(())
    }
}

pub(super) fn yaml_oracle(dir: &Path, harness: &str) -> PathBuf {
    let source = inputs("libyaml");
    // The emitter prefix harness includes the original C file to call
    // the internal analysis helpers before the state dispatcher.
    let includes_emitter = harness == "yaml-emit.c";
    extract(
        &source.join("yaml-0.2.5.tar.gz"),
        "c642ae9b75fee120b2d96c712538bd2cf283228d2337df2cf2988e3c02678ef4",
        dir,
    );
    let original = dir.join("original");
    native::compile(
        Command::new("gcc")
            .current_dir(dir.join("yaml-0.2.5"))
            .args([
                "-O2",
                "-g0",
                "-Iinclude",
                "-I.",
                "-DYAML_VERSION_MAJOR=0",
                "-DYAML_VERSION_MINOR=2",
                "-DYAML_VERSION_PATCH=5",
                "-DYAML_VERSION_STRING=\"0.2.5\"",
                "src/api.c",
                "src/dumper.c",
                "src/loader.c",
                "src/parser.c",
                "src/reader.c",
                "src/scanner.c",
                "src/writer.c",
            ])
            .args((!includes_emitter).then_some("src/emitter.c"))
            .arg(native::fixture_root().join("transfer").join(harness))
            .args((harness == "yaml-event.c").then_some("-Wl,--wrap=free"))
            .arg("-o")
            .arg(&original),
    );
    original
}

pub(super) fn yaml_module(symbol: &str) -> Module {
    let root = inputs("libyaml");
    let elf = root.join("run-parser");
    check_hash(
        &elf,
        "90e84f9c2aba901a1186bc4b67361ad4d11a8045a18e2f9eb78ba054a7e89635",
    );
    module_ir::lift_elf(
        &std::fs::read(elf).unwrap(),
        symbol,
        LinkedOptions::default(),
    )
    .unwrap()
}

#[test]
#[ignore = "requires pinned LibYAML ELF and archive; see docs/evaluation.md"]
fn yaml_events_clear_the_object_and_release_owned_fields_in_order() {
    let dir = native::Scratch::new();
    let m = yaml_module("yaml_event_delete");
    let original = yaml_oracle(&dir.0, "yaml-event.c");
    let resume = resumable(&m, &dir.0, true);
    let projection = nirvana::codegen::module_region::recover(&m).unwrap();
    let reader = region(&m, &dir.0);
    let mut regs = m.initial_registers();
    regs[7] = regs[4] - 32768;
    let start = m.image.memory_offset(regs[7], 2048).unwrap();
    let mut coverage = Coverage::default();
    let mut boundaries = BTreeSet::new();
    let (mut ran, mut releases) = (0, 0);
    for kind in 1..=10 {
        let variants = match kind {
            3 => 8,         // version directive present/absent, zero to three tag directives
            6 | 7 | 9 => 4, // optional anchor and tag
            _ => 1,
        };
        for variant in 0..variants {
            let case = format!("type={kind} variant={variant}");
            let response = run(&original, &wire(&[regs[7], kind, variant], &[]));
            let word =
                |i: usize| u64::from_le_bytes(response[i * 8..i * 8 + 8].try_into().unwrap());
            let size = word(0) as usize;
            let count = word(1) as usize;
            assert!(count <= 8 && size <= 256);
            assert_eq!(response.len(), 80 + 2048 + size);
            let released = (2..2 + count).map(word).collect::<Vec<_>>();
            let (image, after) = response[80..].split_at(2048);
            assert!(after.iter().all(|x| *x == 0), "{case}");
            let mut ram = m.image.memory.clone();
            ram[start - 16..start].fill(0x5a);
            ram[start..start + 2048].copy_from_slice(image);
            let input = wire(&regs, &ram);
            let base = m.image.memory_base;
            let mut observed = Releases::default();
            let report = m
                .program
                .run(
                    &regs,
                    base,
                    &ram,
                    Limits {
                        instructions: STEPS,
                        imports: 8,
                    },
                    &mut observed,
                )
                .unwrap();
            assert!(matches!(report.status, Status::Returned(_)), "{case}");
            assert_eq!(observed.0, released, "{case}");
            let bytes = &report.state.memory;
            assert_eq!(&bytes[start..start + size], after, "{case}");
            assert_eq!(&bytes[start - 16..start], &ram[start - 16..start], "{case}");
            assert_eq!(
                &bytes[start + size..start + 2048],
                &ram[start + size..start + 2048],
                "{case}"
            );
            check_resumed(&report, &resume, &released, &input, &case);

            // Compare the entry-only projection up to its first explicit
            // boundary. In particular, do not attribute a callee's effects
            // to a region which stops at the CALL instruction.
            let (n, &pc) = report
                .state
                .trace
                .iter()
                .enumerate()
                .find(|(_, pc)| projection.boundaries().contains_key(pc))
                .expect("region exit");
            let state = m
                .program
                .run(
                    &regs,
                    base,
                    &ram,
                    Limits {
                        instructions: n,
                        imports: 0,
                    },
                    &mut RejectImports,
                )
                .unwrap();
            assert_eq!(
                state.status,
                Status::Suspended(module_ir::Limit::Instructions),
                "{case}"
            );
            assert_eq!(state.pc, pc, "{case}");
            check_resumed(&state, &resume, &[], &input, &case);
            let answer =
                (projection.boundaries()[&pc] == "RET").then_some(state.state.registers[0]);
            check_region(&reader, &input, &case, pc, answer, &state.state.memory);
            coverage.record(&report);
            boundaries.insert((pc, projection.boundaries()[&pc]));
            ran += 1;
            releases += count;
        }
    }
    assert_eq!(ran, 26);
    assert_eq!(releases, 51);
    coverage.check(&m, 71, 8);
    eprintln!("yaml_event_delete: {ran} events, {releases} releases, boundaries {boundaries:x?}");
}
