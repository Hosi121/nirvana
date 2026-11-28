"""SSE state is an explicit observation profile; scalar replay stays narrow."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from evaluation import state_profiles as profiles, stages, analysis_checks
from evaluation import semantic_pairs, middle_pairs, load_consumer_pairs, loop_recovery
from evaluation.semantics import ProtocolError
import test_semantic_pairs as semantic_fixture
import test_middle_pairs as middle_fixture
import test_load_consumer_pairs as consumer_fixture


def extend(rows, captures):
    for row in rows:
        row['input'] += [0] * 48
        for side in ['expected', 'actual']:
            state = row[side]
            state['registers'][32:32] = [0] * 48
            assert len(state['registers']) == 80 + captures
            if row['budget']:
                state['status'] = [1, row['input'][7], 1, 16]


def write(root, name, rows):
    (root / name).write_text(''.join(json.dumps(row) + '\n' for row in rows))


class StateProfiles(unittest.TestCase):
    def test_v10_binds_the_exact_layout_and_legacy_stages_keep_their_profile(self):
        value = dict(schema=profiles.SSE_SCHEMA, contract=profiles.SSE_CONTRACT,
                     original_registers=80, machine_state=profiles.sse_descriptor())
        self.assertEqual(profiles.for_stages(value, 80), profiles.SSE128)
        for change in ['missing', 'layout', 'sizes', 'boolean', 'extra', 'count', 'legacy']:
            bad = copy.deepcopy(value)
            if change == 'missing': bad.pop('machine_state')
            elif change == 'layout': bad['machine_state']['xmm']['order'] = 'high-low'
            elif change == 'sizes': bad['machine_state']['fault_access_bytes'].append(32)
            elif change == 'boolean': bad['machine_state']['scalar_slots']['start'] = False
            elif change == 'extra': bad['machine_state']['unclaimed'] = True
            elif change == 'count': bad['original_registers'] = 32
            elif change == 'legacy': bad.update(schema='nirvana-evaluation-stages-v9', contract='nirvana-stage-input-state-v9')
            with self.subTest(change=change), self.assertRaises(ProtocolError):
                profiles.for_stages(bad, bad['original_registers'])
        self.assertEqual(profiles.for_stages(dict(schema='nirvana-evaluation-stages-v9'), 32), profiles.SCALAR)
        self.assertEqual(stages.execution_names(profiles.SSE_SCHEMA), stages.V9_EXECUTION_NAMES)
        self.assertEqual(analysis_checks.names_for_schema(profiles.SSE_SCHEMA), analysis_checks.V8_NAMES)

    def test_semantic_replay_retains_xmm_scratch_and_the_fresh_capture_boundary(self):
        for changed in [None, 32, 63, 64, 79, 'initial', 'fault', 'truncated']:
            with tempfile.TemporaryDirectory() as directory, self.subTest(changed=changed):
                root = Path(directory)
                evidence, budgets, rows = semantic_fixture.StatePairTests().fixture(root)
                evidence['source_registers'] = 82
                (root / 'input.ir').write_text('entry=16 registers=82\n')
                extend(rows, 2)
                if type(changed) is int: rows[-1]['actual']['registers'][changed] ^= 1
                elif changed == 'initial':
                    for side in ['expected', 'actual']: rows[0][side]['registers'][79] = 1
                elif changed == 'fault': rows[-1]['actual']['status'][3] = 32
                elif changed == 'truncated': rows[-1]['actual']['registers'].pop()
                write(root, semantic_pairs.FILENAME, rows)
                args = (dict(model=semantic_pairs.MODEL, file=semantic_pairs.FILENAME),
                        dict(status='passed', observations=len(rows)), evidence, budgets, 3, root, 80)
                with self.assertRaises(ProtocolError): semantic_pairs.validate(*args)
                if changed is None:
                    result = semantic_pairs.validate(*args, profile=profiles.SSE128)
                    self.assertEqual((result['rows'], result['mismatches']), (18, 0))
                else:
                    with self.assertRaises(ProtocolError):
                        semantic_pairs.validate(*args, profile=profiles.SSE128)

    def test_middle_replay_uses_all_80_original_words_for_both_transitions(self):
        for saved in [False, True]:
            with tempfile.TemporaryDirectory() as directory, self.subTest(saved=saved):
                root = Path(directory)
                _, entry, rows = middle_fixture.MiddlePairTests().fixture(root, saved)
                e = entry['transition']
                e.update(source_registers=80, lowered_registers=81 if saved else 80)
                for field in ['input_ir', 'lowered_ir', 'middle_ir']:
                    (root / e[field]).write_text(f"entry=16 registers={e['lowered_registers'] if field == 'lowered_ir' else 80}\n")
                extend(rows, 0)
                write(root, e['state_pairs']['file'], rows)
                args = (e['state_pairs'], entry, e, [0, 1, 4], 3, root, 80)
                with self.assertRaises(ProtocolError): middle_pairs.validate(*args)
                self.assertEqual(middle_pairs.validate(*args, profile=profiles.SSE128)['mismatches'], 0)
                rows[-1]['actual']['registers'][63] ^= 1
                write(root, e['state_pairs']['file'], rows)
                with self.assertRaises(ProtocolError): middle_pairs.validate(*args, profile=profiles.SSE128)

    def test_load_consumer_projects_its_declared_capture_but_keeps_xmm_words(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry, budgets, rows = consumer_fixture.fixture(root)
            e = entry['transition']
            e.update(registers=82, private_registers=[80])
            e['folds'][0].update(temporary=80, destination=81)
            for name in load_consumer_pairs.ARTIFACTS.values():
                (root / name).write_text('entry=16 registers=82\n')
            extend(rows, 2)
            write(root, load_consumer_pairs.PAIR_FILE, rows)
            load_consumer_pairs.validate(entry, budgets, 3, root, 80, profile=profiles.SSE128)
            self.assertEqual(e['state_pairs']['private_difference_rows'], 12)
            rows[-1]['actual']['registers'][32] ^= 1
            write(root, load_consumer_pairs.PAIR_FILE, rows)
            with self.assertRaises(ProtocolError):
                load_consumer_pairs.validate(entry, budgets, 3, root, 80, profile=profiles.SSE128)

    def test_loop_endpoints_require_the_declared_wide_fault_profile(self):
        value = dict(status=dict(kind='fault', address=4097, access='read', width=16), memory='00' * 512)
        with self.assertRaises(ProtocolError): loop_recovery.endpoint(value)
        self.assertEqual(loop_recovery.endpoint(value, profile=profiles.SSE128), 'fault')
        value['status']['width'] = 32
        with self.assertRaises(ProtocolError): loop_recovery.endpoint(value, profile=profiles.SSE128)


if __name__ == '__main__':
    unittest.main()
