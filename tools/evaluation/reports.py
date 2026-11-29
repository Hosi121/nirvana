"""Replay retained M0 witnesses and compare identical input/observation contracts.

Search intervals are reported solver results. Replay checks the feasible mapping
cost, artifact hashes and concrete observer outputs; it does not certify that a
search exhausted all mappings or prove the generated C for unobserved inputs.
"""
from collections import Counter
import json
from pathlib import Path

from . import control_graph as cg, semantics, stages, c_footprint as cf
from . import state_memory as sm
from .state_values import protocol as sv
from . import build_identity, analysis_checks
from . import loop_recovery
from .semantic_pairs import unique_object


class Incompatible(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Incompatible(message)


def artifact(root, relative):
    path = (root / relative).resolve()
    require(path.is_relative_to(root.resolve()), 'artifact outside report directory')
    return path


def hashed(path, expected):
    require(isinstance(expected, str) and semantics.sha(path) == expected,
            f'artifact hash mismatch: {path.name}')
    return path


def architecture_shape(value):
    require(isinstance(value, dict), 'architecture record shape')
    if 'schema' not in value:
        require(set(value) <= {'status', 'reason'}
                and value.get('status') in ['not_run', 'evaluator_error'],
                'unversioned architecture record cannot claim checked evidence')
    return value


def index(report):
    require(report['schema'] == 'nirvana-structure-report-v1', 'report schema')
    require(report['metric'] == cg.METRIC, 'metric version')
    flags = report.get('input_flags', [])
    require(isinstance(flags, list) and len(flags) <= 32
            and all(isinstance(flag, str) and flag.startswith('-') and len(flag) <= 256 for flag in flags),
            'input compiler flag profile')
    if 'build' in report['decompiler']:
        require(json.dumps(report['decompiler']['build'],sort_keys=True,allow_nan=False)
                == json.dumps(build_identity.parse(report['decompiler']),sort_keys=True,allow_nan=False),
                'binary build identity differs from retained version output')
    rows = report['rows']
    result = {row['id']: row for row in rows}
    require(len(result) == len(rows) == report['requested_profiles'] == report['summary']['requested'],
            'duplicate, missing or incomplete profile denominator')
    require(bool(rows), 'empty report')
    require(dict(Counter(row['cohort'] for row in rows)) == report['summary']['cohorts'],
            'cohort denominator')
    for row in rows:
        architecture_shape(row.get('stage_checks', {'status': 'not_run'}))
    memory_stages = any(row.get('stage_checks', {}).get('schema') in stages.MEMORY_SCHEMAS
                        for row in rows)
    require(not memory_stages or 'architecture_execution' in report['summary'],
            'missing architecture execution denominator')
    if 'architecture_execution' in report['summary']:
        observed = report['summary']['architecture_execution']
        require(isinstance(observed, dict) and set(observed) <= set(stages.V9_EXECUTION_NAMES)
                and set(stages.LEGACY_NAMES) <= set(observed)
                and (not memory_stages or set(observed) == set(stages.execution_names_for_rows(rows)))
                and observed == stages.execution_summary(rows, names=observed)
                and all(type(n) is int for counts in observed.values() for n in counts.values()),
                'architecture execution denominator')
    analysis_stages = [row for row in rows
                       if row.get('stage_checks', {}).get('schema') in stages.ANALYSIS_SCHEMAS]
    require(not analysis_stages or 'architecture_analysis' in report['summary'],
            'missing architecture analysis denominator')
    if 'architecture_analysis' in report['summary']:
        observed = report['summary']['architecture_analysis']
        require(isinstance(observed, dict) and set(observed) == set(analysis_checks.names_for_rows(rows))
                and observed == analysis_checks.summary(rows)
                and all(type(n) is int for counts in observed.values() for n in counts.values()),
                'architecture analysis denominator')
    require(all('prepare_stdout_sha256' in row['semantics'] for row in analysis_stages),
            'analysis checks require retained probe metadata')
    if 'result_origins' in report['summary']:
        from . import result_origins
        require(report['summary']['result_origins'] == result_origins.summary(rows),
                'result-origin observation denominator')
    binding = report['evaluation'].get('probe_metadata')
    require(binding in [None, 'hashed-probe-json-v1'], 'probe metadata profile')
    if binding is not None:
        require(all('prepare_stdout_sha256' in row['semantics'] for row in rows
                    if 'profile' in row['semantics']), 'missing declared probe metadata binding')
    if report.get('state_memory_sites', {}).get('enabled'):
        require(all('state_memory_sites' in row for row in rows), 'missing state memory denominator')
    value_profile = report.get('state_values', {'enabled': False})
    require(isinstance(value_profile, dict) and type(value_profile.get('enabled')) is bool, 'state value profile')
    require(all(isinstance(row.get('state_values', {}), dict) for row in rows), 'state value row shape')
    if value_profile['enabled']:
        require(value_profile.get('model') == sv.MODEL
                and all('state_values' in row for row in rows), 'missing state value denominator or model')
    else:
        require(all(row.get('state_values', {}).get('status', 'not_run') == 'not_run' for row in rows),
                'state value results require an enabled profile')
    if value_profile['enabled'] or 'state_values' in report['summary']:
        counts = report['summary']['state_values']
        require(isinstance(counts, dict) and all(type(n) is int for n in counts.values())
                and dict(Counter(row.get('state_values', {}).get('status', 'not_run') for row in rows)) == counts,
                'state value summary denominator')
    if 'loop_recovery' in report:
        require(report['loop_recovery'].get('model') == loop_recovery.MODEL
                and report['summary'].get('loop_recovery') == loop_recovery.summary(rows),
                'loop recovery profile or denominator')
        require(all('loop_recovery' in row for row in rows if 'profile' in row['semantics']),
                'missing loop recovery observations')
        if any(row.get('loop_recovery', {}).get('schema') in ['nirvana-loop-recovery-evaluation-v2', 'nirvana-loop-recovery-evaluation-v3', 'nirvana-loop-recovery-evaluation-v4']
               for row in rows):
            require(report['summary'].get('loop_entry_invariants') == loop_recovery.entry_summary(rows),
                    'entry invariant attempt denominator')
    return result


def replay(root, row):
    """Verify artifacts that are present; failures remain named report rows."""
    directory = artifact(root, row['artifacts'])
    for field, name in [('preprocessed_sha256', 'source.i'), ('object_sha256', 'input.o'),
                        ('readable_sha256', 'readable.c')]:
        if field in row:
            hashed(directory / name, row[field])
    result = {'structure': row['structure_status'], 'semantics': row['semantics']['status'],
              'loop_recovery': row.get('loop_recovery', {}).get('status', 'not_run')}
    require((row['structure_status'] == 'measured') == ('distance' in row),
            'missing or unexpected measured distance')
    if 'distance' in row:
        graphs = []
        for stage in ['source_cfg', 'generated_cfg']:
            saved = row[stage]
            path = hashed(directory / f'{stage}.json', saved['graph_sha256'])
            dump = hashed(directory / f'{stage}.stderr.txt', saved['dump_sha256'])
            graph = cg.graph_from_json(json.loads(path.read_text())['graph'])
            raw, stats = cg.parse_dump(dump.read_text(), row['function'] if stage == 'source_cfg' else 'nirvana_readable')
            restored, removed = cg.normalize(raw)
            require(graph == restored and all(saved[k] == v for k, v in {**stats, **removed}.items()),
                    'normalized graph differs from retained compiler dump')
            require(len(graph['nodes']) == saved['nodes'] and len(graph['edges']) == saved['edges'],
                    'graph size summary')
            graphs.append(graph)
        distance = row['distance']
        lo, hi = distance['lower_bound'], distance['upper_bound']
        require(distance['metric'] == cg.METRIC and distance['status'] in ['exact', 'upper_bound'],
                'distance metric or status')
        require(type(lo) is int and type(hi) is int and 0 <= lo <= hi, 'distance interval')
        require(distance['status'] != 'exact' or lo == hi, 'exact distance interval')
        pairs = distance['mapping']
        require(len(dict(pairs)) == len(pairs), 'duplicate mapping source')
        require(cg.mapping_cost(*graphs, dict(pairs)) == hi, 'mapping witness cost')
        result['mapping_cost'] = hi
    semantic = row['semantics']
    require('prepare_stdout_sha256' not in semantic or isinstance(semantic.get('profile'), dict),
            'retained probe metadata requires a semantic profile')
    footprint = row.get('c_footprint', {'status': 'not_run'})
    for side, function in [('source', row['function']), ('generated', 'nirvana_readable')]:
        observed = footprint.get(side, {})
        if observed.get('status') == 'measured':
            raw = hashed(directory / f'{side}_ast.stdout.txt', observed['raw_ast_sha256'])
            require(cf.measure(raw.read_text(), function) == {k: v for k, v in observed.items() if k != 'raw_ast_sha256'},
                    'C footprint differs from retained AST')
    if footprint.get('status') == 'measured':
        require(footprint['source']['status'] == footprint['generated']['status'] == 'measured', 'C footprint coverage')
        require(cf.delta(footprint['source'], footprint['generated']) == footprint['source_generated_delta'], 'C footprint delta')
    result['c_footprint'] = footprint['status']
    architecture = architecture_shape(row.get('stage_checks', {'status': 'not_run'}))
    if 'schema' in architecture:
        require(architecture['schema'] not in stages.ANALYSIS_SCHEMAS
                or 'prepare_stdout_sha256' in semantic, 'analysis checks require retained probe metadata')
        stages.validate(architecture, semantic['profile']['step_limit'], directory / 'semantics',
                        semantic['profile']['requested_cases'], semantic['profile'].get('register_count'), retained=True)
    result['architecture'] = architecture['status']
    result['architecture_analysis'] = {name: next((e['status'] for e in architecture.get('analysis_checks', [])
                                                  if e['name'] == name), 'not_run')
                                       for name in analysis_checks.names_for_schema(architecture.get('schema'))}
    selected = next((e for e in architecture.get('execution', []) if e['name'] == 'selected_semantic'), {})
    state_pairs = (selected.get('semantic') or {}).get('state_pairs')
    if state_pairs:
        result['semantic_state_pairs'] = ('replayed' if selected.get('status') == 'passed'
                                          else 'counterexample' if state_pairs['mismatches'] else 'partial')
    else:
        result['semantic_state_pairs'] = ('metadata_only' if selected.get('semantic')
                                          else selected.get('status', 'not_run'))
    result['semantic_state_pair_rows'] = state_pairs['rows'] if state_pairs else 0
    result['middle_state_pairs'] = {
        e['name']: dict(status='replayed' if e['status'] == 'passed' else e['status'],
                        rows=e['transition']['state_pairs']['rows'])
        for e in architecture.get('execution', [])
        if e['name'] in ['middle_memory', 'middle_saved'] and e.get('transition')}
    memory_sites = row.get('state_memory_sites', {'status': 'not_run'})
    require(memory_sites['status'] in ['not_run', 'unavailable', 'unsupported', 'evaluator_error', 'measured', 'partial'],
            'state memory status')
    if memory_sites['status'] in ['measured', 'partial']:
        require(footprint['status'] == 'measured' and 'prepare_stdout_sha256' in semantic,
                'state memory sites require retained AST and bound probe metadata')
        restored = sm.measure((directory / 'source_ast.stdout.txt').read_text(),
                              (directory / 'generated_ast.stdout.txt').read_text(), row['function'],
                              architecture['selected_c']['parameter_registers'])
        require(json.dumps(restored, sort_keys=True) == json.dumps(memory_sites, sort_keys=True),
                'state memory sites differ from retained AST or ABI')
    result['state_memory_sites'] = memory_sites['status']
    if 'profile' in semantic:
        require(semantic['contract'] == semantics.CONTRACT, 'semantic contract')
        profile = semantic['profile']
        destination = directory / 'semantics'
        result['probe_metadata'] = 'legacy_unbound'
        if 'prepare_stdout_sha256' in semantic:
            raw = hashed(directory / 'semantic_prepare.stdout.txt', semantic['prepare_stdout_sha256'])
            prepared = json.loads(raw.read_text(), object_pairs_hook=unique_object)
            require(isinstance(prepared, dict), 'semantic prepare JSON shape')
            recorded_stages = prepared.pop('stage_checks', None)
            recorded_loop = prepared.pop('loop_recovery', None)
            require(prepared == profile, 'semantic profile differs from retained probe JSON')
            restored = {}
            stages.attach(recorded_stages, restored, destination, profile['step_limit'],
                          profile['requested_cases'], profile.get('register_count'))
            require(restored['stage_checks'] == architecture, 'stage checks differ from retained probe JSON')
            if recorded_loop is not None or 'loop_recovery' in row:
                loop_recovery.attach(recorded_loop, restored, destination, profile['requested_cases'],
                                     profile['step_limit'], required=True)
                require(restored.get('loop_recovery') == row.get('loop_recovery'),
                        'loop recovery differs from retained probe JSON')
                result['loop_recovery'] = row['loop_recovery']['status']
            result['probe_metadata'] = 'replayed'
        for name in semantics.FILES:
            hashed(destination / name, semantic['inputs'][name])
        observed = {}
        for label, prefix, width in [('native', 'native', 5), ('generated_O0', 'generated', 69),
                                     ('generated_O2', 'generated', 69)]:
            if label not in semantic['checks']:
                require(semantic['status'] != 'passed', 'missing passed semantic check')
                continue
            recorded = semantic['checks'][label]
            actual = (directory / f'{label}_run.stdout.txt').read_text()
            check = semantics.compare((destination / f'{prefix}-expected.txt').read_text(),
                                      actual, (destination / f'{prefix}-inputs.txt').read_text(), width)
            require(check == recorded, f'{label} observer replay differs')
            require(check['cases'] == profile['native_cases' if label == 'native' else 'checked_cases'],
                    'semantic observation denominator')
            observed[label] = check['status']
        if semantic['status'] == 'passed':
            require(len(observed) == 3 and all(v == 'passed' for v in observed.values())
                    and profile['suspended'] == 0 and profile['native_cases'] == profile['vectors'],
                    'incomplete passed semantic profile')
        result['checks'] = observed
    else:
        require(semantic['status'] not in ['passed', 'counterexample', 'inconclusive'],
                'missing semantic observation profile')
    values = row.get('state_values', {'status': 'not_run'})
    require(isinstance(values, dict), 'state value shape')
    if values.get('status') in ['equivalent_under_model', 'counterexample_under_model', 'unknown', 'unsupported']:
        require(footprint.get('status') == 'measured' and 'prepare_stdout_sha256' in semantic,
                'state values require retained AST and bound probe metadata')
    result['state_values'] = sv.replay(directory, row)
    return result


def interval_change(before, after):
    if before is None or after is None:
        return 'unmeasured'
    a, b = before, after
    if a['status'] == b['status'] == 'exact' and a['upper_bound'] == b['upper_bound']:
        return 'equal'
    if b['upper_bound'] < a['lower_bound']:
        return 'improved'
    if b['lower_bound'] > a['upper_bound']:
        return 'regressed'
    return 'overlapping_bounds'


def tool_identity(value):
    if value is None:
        return None
    return {key: value.get(key) for key in ['sha256', 'version', 'returncode']}


def commands(row, root):
    """Compare compiler flags while allowing output-directory relocation."""
    origins = {str(root.resolve())}
    outputs = {'preprocess': 'source.i', 'input_compile': 'input.o', 'recompile': 'readable.o'}
    for command in row['commands']:
        name = outputs.get(command['stage'])
        if name is None:
            continue
        argv = command['argv']
        suffix = '/' + str(Path(row['artifacts']) / name)
        for index, arg in enumerate(argv[:-1]):
            output = str(argv[index + 1])
            if arg == '-o' and Path(output).is_absolute() and output.endswith(suffix):
                origins.add(output[:-len(suffix)])

    def operand(arg):
        arg = str(arg)
        for origin in sorted(origins, key=len, reverse=True):
            if arg.startswith(origin + '/'):
                return '$ARTIFACTS' + arg[len(origin):]
        return arg

    result = {}
    for command in row['commands']:
        stage = command['stage']
        if stage not in ['preprocess', 'input_compile', 'recompile', 'source_cfg', 'generated_cfg',
                         'native_compile', 'generated_O0_compile', 'generated_O2_compile']:
            continue
        require(stage not in result, 'duplicate command stage')
        result[stage] = ['$TOOL', *map(operand, command['argv'][1:])]
    return result


def compare(before_path, after_path):
    before_path, after_path = Path(before_path), Path(after_path)
    before, after = (json.loads(path.read_text()) for path in [before_path, after_path])
    left, right = index(before), index(after)
    require(left.keys() == right.keys(), 'different requested profile IDs')
    for key in ['evaluation', 'budgets', 'emission']:
        require(before[key] == after[key], f'changed {key}')
    require(before.get('input_flags', []) == after.get('input_flags', []), 'changed input compiler flags')
    require(before.get('c_footprint') == after.get('c_footprint'), 'changed C footprint profile')
    require(before.get('state_memory_sites') == after.get('state_memory_sites'), 'changed state memory profile')
    value_enabled = [bool(report.get('state_values', {}).get('enabled')) for report in [before, after]]
    require(value_enabled[0] == value_enabled[1], 'changed state value profile')
    if value_enabled[0]:
        for key in ['model', 'scope']:
            require(before['state_values'][key] == after['state_values'][key], 'changed state value model')
        require(tool_identity(before['state_values']['solver']) == tool_identity(after['state_values']['solver']),
                'changed state value solver')
    require(before['corpus']['sha256'] == after['corpus']['sha256'], 'changed corpus manifest')
    for key in ['clang', 'c_compiler']:
        require(tool_identity(before[key]) == tool_identity(after[key]), f'changed {key} tool')
    require({k: tool_identity(v) for k, v in before['compilers'].items()}
            == {k: tool_identity(v) for k, v in after['compilers'].items()}, 'changed input compiler')
    require(before['semantics']['contract'] == after['semantics']['contract'], 'changed observation contract')
    require((before.get('semantic_inputs') or {}).get('sha256')
            == (after.get('semantic_inputs') or {}).get('sha256'), 'changed semantic input file')
    require((before.get('toolchain_manifest') or {}).get('sha256')
            == (after.get('toolchain_manifest') or {}).get('sha256'), 'changed toolchain manifest')
    rows = []
    for key, a in left.items():
        b = right[key]
        for field in ['family', 'cohort', 'source_sha256', 'function', 'compiler', 'optimization']:
            require(a[field] == b[field], f'{key}: changed {field}')
        # Absence on both sides retains failures in the requested denominator.
        # A new successful stage may provide a hash that the baseline lacks.
        for field in ['preprocessed_sha256', 'object_sha256']:
            if field in a and field in b:
                require(a[field] == b[field], f'{key}: changed {field}')
        ac, bc = commands(a, before_path.parent), commands(b, after_path.parent)
        for stage in ac.keys() & bc.keys():
            require(ac[stage] == bc[stage], f'{key}: changed {stage} flags')
        ar, br = replay(before_path.parent, a), replay(after_path.parent, b)
        sa, sb = a['semantics'], b['semantics']
        if 'profile' in sa and 'profile' in sb:
            require(sa['profile'] == sb['profile'], f'{key}: changed semantic profile')
            for name in ['native-inputs.txt', 'native-expected.txt',
                         'generated-inputs.txt', 'generated-expected.txt']:
                require(sa['inputs'][name] == sb['inputs'][name], f'{key}: changed {name}')
        if 'source_cfg' in a and 'source_cfg' in b:
            require(a['source_cfg']['graph_sha256'] == b['source_cfg']['graph_sha256'],
                    f'{key}: changed source graph')
        same_graphs = all(a.get(stage, {}).get('graph_sha256') is not None
                          and a[stage]['graph_sha256'] == b.get(stage, {}).get('graph_sha256')
                          for stage in ['source_cfg', 'generated_cfg'])
        content_change = None
        af, bf = a.get('c_footprint', {}), b.get('c_footprint', {})
        if af.get('status') == bf.get('status') == 'measured':
            require(af['source']['function_fingerprint'] == bf['source']['function_fingerprint'], f'{key}: changed source AST')
            content_change = cf.delta(af['generated'], bf['generated'])
        am, bm = a.get('state_memory_sites', {}), b.get('state_memory_sites', {})
        memory_change = None
        memory_regression = ar['state_memory_sites'] in ['measured', 'partial'] and br['state_memory_sites'] not in ['measured', 'partial']
        if am.get('status') in ['measured', 'partial'] and bm.get('status') in ['measured', 'partial']:
            fields = ['state_register', 'source_parameter', 'state_bytes', 'word_bytes']
            require(all(am['profile'][field] == bm['profile'][field] for field in fields)
                    and am['source'] == bm['source'], f'{key}: changed source memory profile')
            memory_change = sm.delta(am['generated'], bm['generated'])
            memory_regression |= am['generated']['status'] == 'measured' and bm['generated']['status'] != 'measured'
        av, bv = a.get('state_values', {}), b.get('state_values', {})
        if all(v.get('status') in ['equivalent_under_model', 'counterexample_under_model', 'unknown'] for v in [av, bv]):
            fields = ['state_register', 'source_parameter', 'state_bytes', 'word_bytes', 'integer_abi', 'pointer', 'control', 'observations',
                      'memory_base', 'memory_size', 'state_pointer', 'loop_iterations', 'completion', 'definedness','integer_helpers',
                      'division_abstraction','solver_query_limit']
            require(all(av['profile'][field] == bv['profile'][field] for field in fields) and av['source'] == bv['source'],
                    f'{key}: changed source value model')
        old_stages, new_stages = a.get('stage_checks', {}), b.get('stage_checks', {})
        old_checked = {e['name'] for e in old_stages.get('execution', []) if e['status'] == 'passed'}
        new_checked = {e['name'] for e in new_stages.get('execution', []) if e['status'] == 'passed'}
        if old_checked & new_checked:
            require(old_stages['prefix_budgets'] == new_stages['prefix_budgets'],
                    f'{key}: changed architecture prefix budgets')
        lost_checks = sorted(old_checked - new_checked)
        old_analysis = {e['name']: e for e in old_stages.get('analysis_checks', [])}
        new_analysis = {e['name']: e for e in new_stages.get('analysis_checks', [])}
        lost_analysis = sorted(name for name, entry in old_analysis.items()
                               if name not in new_analysis or entry['status'] == 'passed'
                               and new_analysis[name]['status'] != 'passed')
        added_analysis = sorted(name for name, entry in new_analysis.items()
                                if entry['status'] == 'passed'
                                and (name not in old_analysis or old_analysis[name]['status'] != 'passed'))
        old_address, new_address = (entries.get('memory_addresses', {})
                                    for entries in [old_analysis, new_analysis])
        if old_address.get('status') == new_address.get('status') == 'passed':
            old_phi, new_phi = (entry['evidence']['phi_checked'] for entry in [old_address, new_address])
            if old_phi and not new_phi:
                lost_analysis.append('memory_addresses.phi_inputs')
            elif new_phi and not old_phi:
                added_analysis.append('memory_addresses.phi_inputs')
        lost_analysis.sort()
        added_analysis.sort()
        lost_checks.extend(lost_analysis)
        loop_regression = (br['loop_recovery'] in ['counterexample', 'rejected', 'evaluator_error']
                           or ar['loop_recovery'] == 'passed' and br['loop_recovery'] != 'passed')
        if ar['semantic_state_pairs'] == 'replayed' and br['semantic_state_pairs'] != 'replayed':
            lost_checks.append('selected_semantic.state_pairs')
        rows.append({'id': key, 'cohort': a['cohort'],
                     'c_syntax_delta': content_change,
                     'c_footprint_regression': ar['c_footprint'] == 'measured' and br['c_footprint'] != 'measured',
                     'state_memory_regression': memory_regression,
                     'state_memory_delta': memory_change,
                     'state_value_regression': ar['state_values'] == 'equivalent_under_model' and br['state_values'] != 'equivalent_under_model',
                     'distance': 'equal' if same_graphs else interval_change(a.get('distance'), b.get('distance')),
                     'distance_basis': 'identical_graphs' if same_graphs else 'recorded_search_intervals',
                     'before_interval': [a['distance']['lower_bound'], a['distance']['upper_bound']]
                        if 'distance' in a else None,
                     'after_interval': [b['distance']['lower_bound'], b['distance']['upper_bound']]
                        if 'distance' in b else None,
                     'before_semantics': sa['status'], 'after_semantics': sb['status'],
                     'structure_regression': a['structure_status'] == 'measured' and b['structure_status'] != 'measured',
                     'architecture_checks_lost': lost_checks,
                     'analysis_checks_lost': lost_analysis,
                     'analysis_checks_added': added_analysis,
                     'analysis_regression': bool(lost_analysis),
                     'loop_recovery_regression': loop_regression,
                     'architecture_regression': bool(lost_checks)
                        or br['architecture'] in ['counterexample', 'rejected']
                        or ar['architecture'] == 'passed' and br['architecture'] != 'passed',
                     'semantic_regression': sa['status'] == 'passed' and sb['status'] != 'passed',
                     'before_replay': ar, 'after_replay': br})
    return {'schema': 'nirvana-structure-comparison-v2', 'metric': cg.METRIC,
            'before': {'evaluation_revision': before['workspace_revision'], 'evaluation_dirty': before['workspace_dirty'],
                       'binary_build': before['decompiler'].get('build'),
                       'decompiler_sha256': before['decompiler'].get('sha256'),
                       'report_sha256': semantics.sha(before_path)},
            'after': {'evaluation_revision': after['workspace_revision'], 'evaluation_dirty': after['workspace_dirty'],
                      'binary_build': after['decompiler'].get('build'),
                      'decompiler_sha256': after['decompiler'].get('sha256'),
                      'report_sha256': semantics.sha(after_path)},
            'requested': len(rows),
            'structure': dict(Counter(row['distance'] for row in rows)),
            'structure_regressions': sum(row['structure_regression'] for row in rows),
            'structure_distance_regressions': sum(row['distance'] == 'regressed' for row in rows),
            'candidate_semantics': dict(Counter(row['after_semantics'] for row in rows)),
            'architecture_regressions': sum(row['architecture_regression'] for row in rows),
            'analysis_regressions': sum(row['analysis_regression'] for row in rows),
            'c_footprint_regressions': sum(row['c_footprint_regression'] for row in rows),
            'state_memory_regressions': sum(row['state_memory_regression'] for row in rows),
            'state_value_regressions': sum(row['state_value_regression'] for row in rows),
            'state_value_counterexamples': sum(row['after_replay']['state_values'] == 'counterexample_under_model' for row in rows),
            'candidate_state_values': dict(Counter(row['after_replay']['state_values'] for row in rows)),
            'candidate_architecture': dict(Counter(row['after_replay']['architecture'] for row in rows)),
            'candidate_execution': stages.execution_summary(after['rows'],
                names=stages.execution_names_for_rows(before['rows'] + after['rows'])),
            'candidate_analysis': analysis_checks.summary(after['rows'],
                names=analysis_checks.names_for_rows(before['rows'] + after['rows'])),
            'candidate_semantic_state_pairs': dict(Counter(row['after_replay']['semantic_state_pairs'] for row in rows)),
            'semantic_regressions': sum(row['semantic_regression'] for row in rows),
            'loop_recovery_regressions': sum(row['loop_recovery_regression'] for row in rows),
            'candidate_loop_recovery': loop_recovery.summary(after['rows']),
            'candidate_loop_entry_invariants': loop_recovery.entry_summary(after['rows']),
            'resources': 'See per-command samples; timing comparisons need controlled repeated runs.',
            'rows': rows}


def reanalyze(path, *, max_states=None, seconds=None):
    """Refine saved graph distances after replay, preserving original run costs.

    The result belongs beside the original report, where its retained artifact
    paths resolve. Caller writes to a new filename; no native/C rerun is claimed.
    """
    path = Path(path)
    report = json.loads(path.read_text())
    index(report)
    original_evaluation = dict(report['evaluation'])
    budgets = report['budgets']
    max_states = budgets['search_states'] if max_states is None else max_states
    seconds = budgets['search_seconds'] if seconds is None else seconds
    require(type(max_states) is int and max_states >= 1 and 0 < seconds < float('inf'),
            'positive finite graph search budgets required')
    for row in report['rows']:
        replay(path.parent, row)
        if 'distance' not in row:
            continue
        directory = artifact(path.parent, row['artifacts'])
        graphs = [cg.graph_from_json(json.loads((directory / f'{stage}.json').read_text())['graph'])
                  for stage in ['source_cfg', 'generated_cfg']]
        row['distance'] = cg.distance(*graphs, max_states=max_states, seconds=seconds)
    budgets.update(search_states=max_states, search_seconds=seconds)
    report['evaluation']['metric_sha256'] = semantics.sha(cg.__file__)
    report['summary']['distances'] = dict(Counter(row['distance']['status'] for row in report['rows'] if 'distance' in row))
    report['reanalysis'] = {'source_report': path.name, 'source_report_sha256': semantics.sha(path),
                            'original_evaluation': original_evaluation,
                            'replay_sha256': semantics.sha(__file__),
                            'resources': 'Original command samples retained; only graph search was rerun.'}
    return report
