"""Shape and cross-artifact checks for a final-display quality observation.

This validates retained membership and counts, not a proof of source-variable
identity or an independent reconstruction of the semantic operation bindings.
"""
import json
from collections import Counter
from pathlib import Path

MODEL = 'nirvana-selected-result-origins-v1'
FILE = 'selected-result-origins.json'
KINDS = {'population-count', 'leading-zeros', 'trailing-zeros',
         'unsigned-quotient', 'signed-quotient', 'unsigned-remainder', 'signed-remainder'}


def validate(marker, directory):
    def require(condition, message):
        if not condition:
            raise ValueError('result origins: ' + message)
    require(isinstance(marker, dict) and set(marker) == {'model', 'status', 'file', 'summary', 'reason'}
            and marker['model'] == MODEL and marker['file'] == FILE, 'marker')
    require(marker['status'] in ['measured', 'unavailable'], 'status')
    path = Path(directory) / FILE
    require(path.stat().st_size <= 16 * 1024 * 1024, 'artifact size')
    report = json.loads(path.read_text())
    require(report['model'] == MODEL and report['status'] == marker['status'], 'artifact binding')
    if marker['status'] == 'unavailable':
        require(marker['summary'] is None and isinstance(marker['reason'], str)
                and bool(marker['reason']) and report.get('reason') == marker['reason'], 'unavailable reason')
        return
    require(isinstance(marker['summary'], dict)
            and set(marker['summary']) == {'results', 'materialized_results', 'expression_results', 'locals_with_other_definitions'}
            and all(type(n) is int and 0 <= n <= 4096 for n in marker['summary'].values()), 'summary counts')
    require(marker['reason'] is None and report.get('scope') == 'selected-display-bindings-and-c-local-membership'
            and report.get('source_phase') == 'selected-display'
            and report.get('input_ir') == 'selected-signed-input.ir.txt', 'source phase')
    require((Path(directory) / report['input_ir']).is_file(), 'source artifact')
    selected = json.loads((Path(directory) / 'selected-signed-storage.json').read_text())
    require(selected['status'] == 'checked' and selected['source_phase'] == 'prepared-display', 'selected source')
    locals_, records = report['locals'], report['records']
    require(isinstance(locals_, list) and isinstance(records, list) and len(records) <= 4096
            and len(locals_) == len(selected['locals']), 'record/local count')
    members = {}
    for index, (local, chosen) in enumerate(zip(locals_, selected['locals'])):
        require(local['name'] == chosen['name'] and local['registers'] == chosen['registers'], 'local membership')
        for register in local['registers']:
            require(type(register) is int and register not in members, 'unique member')
            members[register] = index
        require(all(type(local[k]) is int and 0 <= local[k] <= 16384
                    for k in ['plain_result_writes', 'conditional_result_writes', 'other_writes']), 'definition counts')
    seen, plain, conditional = set(), set(), set()
    materialized = 0
    for record in records:
        require(type(record['value']) is int and 0 <= record['value'] < 65536
                and record['value'] not in seen and record['kind'] in KINDS, 'scoped binding')
        seen.add(record['value'])
        require(record['input_bits'] in ([8, 16, 32, 64] if record['kind'] in ['leading-zeros', 'trailing-zeros'] else [None]), 'input bits')
        origin, destination = record['origin'], record['destination']
        require(type(origin['instruction']) is int and 0 <= origin['instruction'] < 2**64
                and (origin['assignment'] is None or type(origin['assignment']) is int and 0 <= origin['assignment'] <= 16384)
                and origin['operand'] in ['value', 'address', 'control'], 'origin')
        require(type(record['direct']) is bool and type(record['conditional']) is bool, 'context')
        require(destination['kind'] in ['register', 'memory-value', 'memory-address', 'return', 'branch'], 'destination')
        expected_operand = 'address' if destination['kind'] == 'memory-address' else 'control' if destination['kind'] in ['return', 'branch'] else 'value'
        require(origin['operand'] == expected_operand
                and (origin['assignment'] is None) == (expected_operand == 'control'), 'destination origin')
        if destination['kind'] == 'register':
            require(type(destination['register']) is int and 0 <= destination['register'] < selected['registers']
                    and type(destination['version']) is int and 0 <= destination['version'] < 65536, 'register definition')
        if destination['kind'] == 'memory-value':
            require(destination['bits'] in [8, 16, 32, 64], 'memory width')
        local = record['local']
        require(local is None or type(local) is int and 0 <= local < len(locals_), 'local index')
        expected = members.get(destination['register']) if record['direct'] and destination['kind'] == 'register' else None
        require(local == expected, 'result-to-local binding')
        if local is not None:
            materialized += 1
            key = (local, origin['instruction'], origin['assignment'])
            (conditional if record['conditional'] else plain).add(key)
    plain_counts = Counter(k[0] for k in plain)
    conditional_counts = Counter(k[0] for k in conditional - plain)
    for index, local in enumerate(locals_):
        require(local['plain_result_writes'] == plain_counts[index]
                and local['conditional_result_writes'] == conditional_counts[index], 'result definition counts')
    summary = {'results': len(records), 'materialized_results': materialized,
               'expression_results': len(records) - materialized,
               'locals_with_other_definitions': sum(l['plain_result_writes'] + l['conditional_result_writes'] > 0
                                                   and l['other_writes'] > 0 for l in locals_)}
    require(marker['summary'] == report['summary'] == summary, 'summary')


def summary(rows):
    observations = [row.get('stage_checks', {}).get('selected_c', {}).get('result_origins', {}) for row in rows]
    counts = Counter()
    for observation in observations:
        if observation.get('status') == 'measured':
            counts.update(observation['summary'])
    return {'statuses': dict(Counter(o.get('status', 'not_run') for o in observations)),
            'counts': dict(counts)}
