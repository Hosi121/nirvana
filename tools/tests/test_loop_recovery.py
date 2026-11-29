"""Loop endpoint replay preserves faults, RAM, coverage and artifact binding."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from evaluation import loop_recovery as lr
from evaluation.semantics import ProtocolError


class LoopRecoveryTests(unittest.TestCase):
    def latches(self, directory, value):
        self.guarded(directory, value)
        value['schema'] = 'nirvana-loop-recovery-evaluation-v4'
        value['candidate'].update(kind='loop_latches', proposal_model='source-bound-loop-latch-sharing-v1',
            lanes=None, completion='acyclic', checked=2, region=dict(
                model='source-bound-dag-replacement-v1', paths=2, cuts=2, registers=12,
                instructions_before=100, instructions_after=40, header=113, canonical=104,
                other=151, join=179, counter=3, delta=1,
                source_ir='loop-region-source.ir.txt', program_ir='loop-region-candidate.ir.txt'))
        for name in ['loop-region-source.ir.txt', 'loop-region-candidate.ir.txt']:
            (directory / name).write_text('metadata fixture: ' + name)
        (directory / 'loop-completion.smt2').unlink()
        return value

    def test_latch_v4_distinguishes_acyclic_regions_from_loop_unfolding(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            self.latches(directory, value)
            result = self.validate(value, directory)
            self.assertEqual(self.validate(result, directory, retained=True), result)
            self.assertEqual(lr.entry_summary([{'loop_recovery': result}]), {'not_attempted': 1})
            for name in ['loop-region-source.ir.txt', 'loop-region-candidate.ir.txt']:
                path = directory / name
                original = path.read_bytes()
                path.write_bytes(original + b' changed')
                with self.subTest(name=name), self.assertRaises(ProtocolError):
                    self.validate(result, directory, retained=True)
                path.write_bytes(original)

    def test_latch_v4_rejects_foreign_models_counts_paths_and_completion_claims(self):
        for mutation in ['model', 'paths', 'cuts', 'boolean_cuts', 'bound', 'counter', 'zero_delta',
                         'completion', 'lanes', 'path', 'downgrade']:
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as temporary:
                directory, value, _ = self.fixture(Path(temporary))
                self.latches(directory, value)
                c = value['candidate']; r = c['region']
                if mutation == 'model': r['model'] = 'source-bound-guarded-region-roll-v1'
                elif mutation == 'paths': r['paths'] = 1
                elif mutation == 'cuts': r['cuts'] = 3
                elif mutation == 'boolean_cuts': r['cuts'] = True
                elif mutation == 'bound': r['instructions_before'] = 129
                elif mutation == 'counter': r['counter'] = r['registers']
                elif mutation == 'zero_delta': r['delta'] = 0
                elif mutation == 'completion': c['completion'] = 'unsat'
                elif mutation == 'lanes': c['lanes'] = 2
                elif mutation == 'path': r['source_ir'] = '../foreign'
                else: value['schema'] = 'nirvana-loop-recovery-evaluation-v3'
                with self.assertRaises(ProtocolError): self.validate(value, directory)

    def test_v4_keeps_the_existing_guarded_completion_contract(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            self.guarded(directory, value)
            value['schema'] = 'nirvana-loop-recovery-evaluation-v4'
            value['candidate']['region'] = None
            self.validate(value, directory)
            value['candidate']['completion'] = 'acyclic'
            with self.assertRaises(ProtocolError): self.validate(value, directory)

    def guarded(self, directory, value):
        value.update(schema='nirvana-loop-recovery-evaluation-v3', entry_attempt=None)
        value['candidate'].update(kind='guarded_regions', proposal_model='source-bound-guarded-region-roll-v1',
            lanes=4, checked=10, context_model='checked-region-function-context-v1', entry_invariants=None,
            dense_source_ir='loop-dense-source.ir.txt', dense_candidate_ir='loop-dense-candidate.ir.txt')
        for name in ['loop-dense-source.ir.txt', 'loop-dense-candidate.ir.txt',
                     *[f'loop-cut-{n}.smt2' for n in range(10)]]:
            (directory / name).write_text('metadata fixture: ' + name)
        return value

    def test_guarded_v3_binds_dense_sources_cut_count_and_retained_artifacts(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            self.guarded(directory, value)
            result = self.validate(value, directory)
            self.assertEqual(self.validate(result, directory, retained=True), result)
            self.assertEqual(lr.entry_summary([{'loop_recovery': result}]), {'not_attempted': 1})
            for name in ['loop-dense-source.ir.txt', 'loop-dense-candidate.ir.txt', 'loop-cut-9.smt2']:
                path = directory / name
                original = path.read_bytes()
                path.write_bytes(original + b' altered')
                with self.subTest(name=name), self.assertRaises(ProtocolError):
                    self.validate(result, directory, retained=True)
                path.write_bytes(original)

    def test_guarded_v3_rejects_wrong_model_scope_completion_and_downgraded_records(self):
        for mutation in ['kind', 'model', 'context', 'lanes', 'boolean_lanes', 'checked', 'method',
                         'entry', 'completion', 'dense_path', 'downgrade']:
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as temporary:
                directory, value, _ = self.fixture(Path(temporary))
                self.guarded(directory, value)
                candidate = value['candidate']
                if mutation == 'kind': candidate['kind'] = []
                elif mutation == 'model': candidate['proposal_model'] = 'source-bound-rolled-loop-proposal-v1'
                elif mutation == 'context': candidate['context_model'] = 'checked-rolled-function-context-v1'
                elif mutation == 'lanes': candidate['lanes'] = 3
                elif mutation == 'boolean_lanes': candidate['lanes'] = True
                elif mutation == 'checked': candidate['checked'] -= 1
                elif mutation == 'method': candidate['proof_method'] = 'exhaustive_partitions'
                elif mutation == 'entry': value['entry_attempt'] = dict(status='not_applicable', phase=None,
                    header=None, normalizers=0, before_lanes=4, after_lanes=4, seconds=0.0)
                elif mutation == 'completion': candidate['completion'] = 'unknown'
                elif mutation == 'dense_path': candidate['dense_source_ir'] = '../outside'
                else: value['schema'] = 'nirvana-loop-recovery-evaluation-v2'
                with self.assertRaises(ProtocolError): self.validate(value, directory)

    def test_existing_inductive_lane_proof_remains_valid_under_explicit_v3_kind(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            self.inductive(directory, value)
            value['schema'] = 'nirvana-loop-recovery-evaluation-v3'
            value['candidate'].update(kind='load_update_store', proposal_model='source-bound-rolled-loop-proposal-v1',
                lanes=4, dense_source_ir='loop-dense-source.ir.txt', dense_candidate_ir='loop-dense-candidate.ir.txt')
            for name in ['loop-dense-source.ir.txt', 'loop-dense-candidate.ir.txt']:
                (directory / name).write_text('metadata fixture: ' + name)
            result = self.validate(value, directory)
            self.assertEqual(self.validate(result, directory, retained=True), result)
            self.assertEqual(lr.entry_summary([{'loop_recovery': result}]), {'used_in_ir': 1})

    def test_paired_base_origin_is_explicit_without_relaxing_legacy_entry_records(self):
        base = dict(status='not_applicable', phase=None, header=None, normalizers=0,
                    before_lanes=2, after_lanes=2, seconds=0.0, origin='paired_base')
        lr.entry_attempt(base, 1.0)
        for mutate in [
            lambda e: e.pop('origin'),
            lambda e: e.update(origin='unproved'),
            lambda e: e.update(origin=[]),
            lambda e: e.update(before_lanes=True),
            lambda e: e.update(before_lanes=1),
            lambda e: e.update(before_lanes=3, after_lanes=3),
            lambda e: e.update(after_lanes=1),
            lambda e: e.update(after_lanes=9),
            lambda e: e.update(status='used_in_ir'),
        ]:
            e = copy.deepcopy(base)
            mutate(e)
            with self.subTest(record=e), self.assertRaises(ProtocolError):
                lr.entry_attempt(e, 1.0)
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            self.inductive(directory, value)
            value['entry_attempt'].update(before_lanes=2, origin='paired_base')
            self.validate(value, directory)
            value['candidate']['entry_invariants'] = None
            with self.assertRaises(ProtocolError):
                self.validate(value, directory)

    def fixture(self, root):
        directory = root / 'semantics'
        directory.mkdir()
        memory = bytes((n * 29 + 7) & 255 for n in range(512))
        regs = [0] * 32
        regs[4], regs[7] = 4600, lr.U64
        endpoints = [
            {'status': {'kind': 'returned', 'value': 17}, 'memory': memory.hex()},
            {'status': {'kind': 'fault', 'address': lr.U64, 'access': 'read', 'width': 8}, 'memory': memory.hex()},
        ]
        rows = [{'case': case, 'initial': initial, 'input': regs, 'ram': memory.hex(),
                 **{name: copy.deepcopy(endpoint) for name in ['machine', 'display', 'recovered']}}
                for case, endpoint in enumerate(endpoints) for initial in [0, lr.U64]]
        (directory / 'loop-endpoints.jsonl').write_text(''.join(json.dumps(row) + '\n' for row in rows))
        (directory / 'generated-inputs.txt').write_text((f'{lr.U64} 0 0 0 0\n') * 2)
        (directory / 'generated-expected.txt').write_text(''.join(
            ' '.join(map(str, lr.observer_words(value))) + '\n' for value in endpoints))
        for name in ['loop-source.ir.txt', 'loop-recovered.ir.txt', 'loop-baseline.c', 'loop-candidate.c',
                     'loop-completion.smt2', 'loop-comparison.smt2', 'loop-cut-0.smt2']:
            (directory / name).write_text('metadata fixture: ' + name)
        (root / 'readable.c').write_bytes((directory / 'loop-candidate.c').read_bytes())
        candidate = dict(source_registers=40, program_registers=44, parameters=[4, 7], group=0,
                         structured=True, locals=9, completion='unsat', proof_method='cut_composition',
                         checked=1, context_model='checked-rolled-function-context-v1', outside_instructions=25,
                         original_region_instructions=90, candidate_region_instructions=32, future_reads_checked=19,
                         source_ir='loop-source.ir.txt', program_ir='loop-recovered.ir.txt', baseline_c='loop-baseline.c',
                         candidate_c='loop-candidate.c', states='loop-endpoints.jsonl')
        value = dict(schema='nirvana-loop-recovery-evaluation-v1', model=lr.MODEL, contract=lr.CONTRACT,
                     selected=True, retention=None, attempt_seconds=0.5, baseline=dict(structured=False, locals=8),
                     candidate=candidate, endpoint=dict(status='passed', cases=2, observations=8, step_limit=4096,
                     private_initializers=[0, lr.U64], comparisons=['display_zero', 'recovered_zero', 'display_ones', 'recovered_ones'],
                     witness=None))
        return directory, value, rows

    def validate(self, value, directory, **kwargs):
        return lr.validate(value, directory, 2, 4096, [4, 7], 32, **kwargs)

    def write_rows(self, directory, rows):
        (directory / 'loop-endpoints.jsonl').write_text(''.join(json.dumps(row) + '\n' for row in rows))

    def inductive(self, directory, value):
        value['schema'] = 'nirvana-loop-recovery-evaluation-v2'
        value['entry_attempt'] = dict(status='used_in_ir', phase=None, header=32,
            normalizers=3, before_lanes=3, after_lanes=4, seconds=0.25)
        value['candidate']['entry_invariants'] = dict(
            model='checked-loop-entry-induction-v1', header=32, source_registers=12, normalizers=3,
            base='unsat', feedback='unsat', source_ir='loop-entry-source.ir.txt',
            normalizers_ir='loop-entry-normalizers.ir.txt', base_smt='loop-entry-base.smt2',
            feedback_smt='loop-entry-feedback.smt2')
        for name in lr.entry_artifacts(value['candidate']['entry_invariants'], value['entry_attempt']):
            (directory / name).write_text('metadata fixture: ' + name)
        return value

    def test_source_induction_artifacts_and_attempt_denominator_are_bound(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            self.inductive(directory, value)
            result = self.validate(value, directory)
            self.assertEqual(self.validate(result, directory, retained=True), result)
            self.assertEqual(lr.entry_summary([{'loop_recovery': result}, {}]),
                             {'used_in_ir': 1, 'not_run': 1})
            for name in lr.entry_artifacts(value['candidate']['entry_invariants'], value['entry_attempt']):
                path = directory / name
                data = path.read_bytes()
                path.write_bytes(data + b' altered')
                with self.subTest(name=name), self.assertRaises(ProtocolError):
                    self.validate(result, directory, retained=True)
                path.write_bytes(data)

    def test_entry_proof_scope_and_failure_status_cannot_be_forged(self):
        for mutation in ['phase', 'header', 'normalizers', 'source', 'model', 'base', 'feedback',
                         'path', 'time', 'lanes', 'status', 'missing_trace', 'missing_proof']:
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as temporary:
                directory, value, _ = self.fixture(Path(temporary))
                self.inductive(directory, value)
                attempt, proof = value['entry_attempt'], value['candidate']['entry_invariants']
                if mutation == 'phase': attempt['phase'] = 'base'
                elif mutation == 'header': proof['header'] += 1
                elif mutation == 'normalizers': proof['normalizers'] -= 1
                elif mutation == 'source': proof['source_registers'] = 740
                elif mutation == 'model': proof['model'] = 'unchecked'
                elif mutation in ['base', 'feedback']: proof[mutation] = 'unknown'
                elif mutation == 'path': proof['source_ir'] = '../outside'
                elif mutation == 'time': attempt['seconds'] = float('nan')
                elif mutation == 'lanes': attempt['after_lanes'] = 3
                elif mutation == 'status': attempt.update(status='fact_counterexample', phase='feedback')
                elif mutation == 'missing_trace': value['entry_attempt'] = None
                else: value['candidate']['entry_invariants'] = None
                with self.assertRaises(ProtocolError): self.validate(value, directory)

    def test_failed_and_unused_entry_proposals_keep_the_checked_base_candidate(self):
        for status in ['not_applicable', 'skipped_budget', 'build_unavailable', 'fact_unknown',
                       'fact_counterexample', 'proved_unused', 'proposal_unavailable',
                       'candidate_unproved', 'context_unavailable']:
            with self.subTest(status=status), tempfile.TemporaryDirectory() as temporary:
                directory, value, _ = self.fixture(Path(temporary))
                self.inductive(directory, value)
                attempt = value['entry_attempt']
                attempt.update(status=status, after_lanes=3)
                if status in ['not_applicable', 'skipped_budget', 'build_unavailable']:
                    attempt.update(header=None, normalizers=0)
                if status in ['fact_unknown', 'fact_counterexample']: attempt['phase'] = 'feedback'
                value['candidate']['entry_invariants'] = None
                self.assertEqual(self.validate(value, directory)['status'], 'passed')
                self.assertEqual(lr.entry_summary([{'loop_recovery': value}]), {status: 1})

    def test_replays_full_endpoint_records_and_every_retained_artifact(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            result = self.validate(value, directory)
            self.assertEqual(result['status'], 'passed')
            self.assertEqual(self.validate(result, directory, retained=True), result)
            for name in result['candidate']['artifact_sha256']:
                path = directory / name
                original = path.read_bytes()
                path.write_bytes(original + b' altered')
                with self.subTest(name=name), self.assertRaises(ProtocolError):
                    self.validate(result, directory, retained=True)
                path.write_bytes(original)

    def test_fault_ram_return_input_and_private_state_mutations_cannot_claim_success(self):
        for field in ['return', 'address', 'access', 'width', 'memory', 'input', 'ram', 'case', 'initial']:
            with self.subTest(field=field), tempfile.TemporaryDirectory() as temporary:
                directory, value, rows = self.fixture(Path(temporary))
                row = rows[2]
                if field == 'return': rows[0]['recovered']['status']['value'] ^= 1
                elif field == 'address': row['recovered']['status']['address'] ^= 1
                elif field == 'access': row['recovered']['status']['access'] = 'write'
                elif field == 'width': row['recovered']['status']['width'] = 4
                elif field == 'memory': row['recovered']['memory'] = '00' + row['recovered']['memory'][2:]
                elif field == 'input': row['input'] = [1] + row['input'][1:]
                elif field == 'ram': row['ram'] = '00' + row['ram'][2:]
                elif field == 'case': row['case'] = 0
                else: row['initial'] = 1
                self.write_rows(directory, rows)
                with self.assertRaises(ProtocolError): self.validate(value, directory)

    def test_coverage_proof_counts_and_selected_c_are_bound(self):
        for field in ['count', 'cases', 'parameters', 'method', 'completion', 'selection', 'source', 'time', 'selected-c']:
            with self.subTest(field=field), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                directory, value, _ = self.fixture(root)
                if field == 'count': value['endpoint']['observations'] -= 2
                elif field == 'cases': value['endpoint']['cases'] -= 1
                elif field == 'parameters': value['candidate']['parameters'] = [0, 1]
                elif field == 'method': value['candidate']['proof_method'] = 'assumed'
                elif field == 'completion': value['candidate']['completion'] = 'unknown'
                elif field == 'selection': value['retention'] = 'unknown'
                elif field == 'source': value['candidate']['source_ir'] = '../outside'
                elif field == 'time': value['attempt_seconds'] = float('nan')
                else: (root / 'readable.c').write_text('unrelated C')
                with self.assertRaises(ProtocolError): self.validate(value, directory)

    def test_counterexample_and_budget_limit_remain_distinct_from_success(self):
        for status in ['counterexample', 'budget_exhausted']:
            with self.subTest(status=status), tempfile.TemporaryDirectory() as temporary:
                directory, value, rows = self.fixture(Path(temporary))
                if status == 'counterexample': rows[0]['recovered']['status']['value'] ^= 1
                else: rows[0]['recovered']['status'] = {'kind': 'suspended'}
                self.write_rows(directory, rows)
                value['endpoint'].update(status=status, witness='loop-recovery.witness.txt')
                (directory / 'loop-recovery.witness.txt').write_text('replayed mismatch or bounded execution')
                self.assertEqual(self.validate(value, directory)['status'], status)

    def test_unaccepted_proof_keeps_the_original_and_has_no_candidate_observations(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory, value, _ = self.fixture(Path(temporary))
            value.update(selected=False, retention='unknown', candidate=None)
            value['endpoint'].update(status='not_applied', observations=0)
            self.assertEqual(self.validate(value, directory)['status'], 'not_applied')
            value['selected'] = True
            with self.assertRaises(ProtocolError): self.validate(value, directory)


if __name__ == '__main__':
    unittest.main()
