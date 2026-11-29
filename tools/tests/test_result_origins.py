"""Final-display observations retain their selected local membership and phase."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from evaluation import result_origins as origins


class ResultOriginsTests(unittest.TestCase):
    def fixture(self, directory):
        selected = {'status': 'checked', 'source_phase': 'prepared-display', 'registers': 8,
                    'locals': [{'name': 'value0', 'registers': [3, 4]}]}
        summary = {'results': 1, 'materialized_results': 1, 'expression_results': 0,
                   'locals_with_other_definitions': 1}
        report = {'model': origins.MODEL, 'status': 'measured',
                  'scope': 'selected-display-bindings-and-c-local-membership',
                  'source_phase': 'selected-display', 'input_ir': 'selected-signed-input.ir.txt',
                  'summary': summary, 'locals': [{'name': 'value0', 'registers': [3, 4],
                    'plain_result_writes': 1, 'conditional_result_writes': 0, 'other_writes': 2}],
                  'records': [{'value': 6, 'kind': 'population-count', 'input_bits': None,
                    'origin': {'instruction': 17, 'assignment': 0, 'operand': 'value'},
                    'destination': {'kind': 'register', 'register': 3, 'version': 9},
                    'direct': True, 'conditional': False, 'local': 0}]}
        marker = {'model': origins.MODEL, 'status': 'measured', 'file': origins.FILE,
                  'summary': summary, 'reason': None}
        (directory / 'selected-signed-storage.json').write_text(json.dumps(selected))
        (directory / 'selected-signed-input.ir.txt').write_text('retained final display')
        return marker, report

    def check(self, marker, report, directory):
        (directory / origins.FILE).write_text(json.dumps(report))
        origins.validate(marker, directory)

    def test_other_definitions_remain_distinct_from_the_semantic_result(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            marker, report = self.fixture(root)
            self.check(marker, report, root)
            for field in ['materialized_results', 'locals_with_other_definitions']:
                changed = copy.deepcopy(report)
                changed['summary'][field] = 0
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'summary'):
                    self.check(marker, changed, root)

    def test_wrong_source_phase_membership_and_occurrence_context_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            marker, report = self.fixture(root)
            mutations = [
                lambda r: r.update(source_phase='before-presentation'),
                lambda r: r['locals'][0].update(name='bit_count'),
                lambda r: r['locals'][0].update(registers=[4, 3]),
                lambda r: r['records'][0]['destination'].update(register=7),
                lambda r: r['records'][0]['origin'].update(operand='address'),
                lambda r: r['records'].append(copy.deepcopy(r['records'][0])),
            ]
            for mutate in mutations:
                changed = copy.deepcopy(report)
                mutate(changed)
                with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                    self.check(marker, changed, root)

    def test_unavailable_observation_preserves_its_reason(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            marker = {'model': origins.MODEL, 'status': 'unavailable', 'file': origins.FILE,
                      'summary': None, 'reason': 'result-origin limit'}
            report = {'model': origins.MODEL, 'status': 'unavailable', 'reason': marker['reason']}
            self.check(marker, report, root)
            report['reason'] = 'different'
            with self.assertRaisesRegex(ValueError, 'reason'):
                self.check(marker, report, root)


if __name__ == '__main__':
    unittest.main()
