#!/usr/bin/env python3
"""Rank functions in unedited --emit module-locals-c output by physical lines.

Function lines include the identifying comment through the closing brace.
Steps count emitted sites, resume_cases count distinct PCs. resume_pcs_sha256
hashes their sorted decimal values, one per line, including the last LF.
register_only_steps
counts explicitly marked sites in partially recovered functions only.
Resume lines span nv_resume through the switch close. Reloads count emitted
assignments there (including defaults), with repetitions counted after the
first identical assignment in each function. These static counts measure
the size of emitted code. Body gotos exclude the resume switch itself.
body_reloads counts standalone named-local loads from registers before nv_resume.
body_budget_returns counts early returns at all steps, including unlabelled copies.
Legacy budget checks using goto remain in body_exit_gotos.
partial_loop_heads lists the first guest PC of each local loop recovered
in a fallback body. placed_cases links key groups to their first step and
its direct resume label. comparisons links each sequential comparison to its
source and branch PCs. For a stored result, intervening_pcs lists the steps
between its definition and the test. The optional inferred_operand gives static evidence
for a role, not the provenance of an arbitrary resume value. Writebacks
list stores in instruction order and only the recognized EAX setters.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


HEADER = re.compile(r"/\* function (.*) at (0x[0-9a-f]+), size \d+ \*/")
LABEL = r"(\d+(?:_writeback|_result_i32_(?:neg)?\d+)?)"
STEP = re.compile(r"(?:nv_step_" + LABEL
                  + r": )?if \(!nv_begin_step\(f, (0x[0-9a-f]+)\)\) "
                  + r"(?:return;|\{ return; \})((?: /\* .*? \*/)*)")
LEGACY_STEP = re.compile(r"nv_step_" + LABEL + r": ; /\* (0x[0-9a-f]+) \*/")
RECHECK = re.compile(r"nv_pending = !{1,2}\([^;]+\);")
CASE = re.compile(r"case UINT64_C\((\d+)\):(?: (" + RECHECK.pattern + r"))?(?: goto nv_step_" + LABEL + r";)?")
JUMP = re.compile(r"goto nv_step_" + LABEL + r";")
SELECTOR_KEY = re.compile(r"case UINT64_C\((\d+)\):")
TARGET_GUARD = re.compile(r"if \(nv_target != UINT64_C\((0x[0-9a-f]+)\)\) break;")
REFILL = (r"(?:input_stream|input_cursor|bit_buffer|input_byte|shifted_buffer|refilled_buffer|"
          r"next_cursor|remaining_bytes|new_bit_count)(?:_\d+)?")
RELOAD = re.compile(r"(?:v_\d+|phi_tmp|phi_condition|" + REFILL + r") = r\[\d+\];")
DEFINITION = re.compile(r"(" + REFILL + r") = r\[(\d+)\] = .+;")
ROLE = re.compile(
    r"const (?:u?int32_t) (?P<name>\w+) = (?P<value>[^;]+); /\* inferred: "
    r"(?P<field>r\[\d+\][+-]0x[0-9a-f]+), load (?P<load_pc>0x[0-9a-f]+)"
    r"(?: via (?P<load_base>r\[\d+\]) \(copy (?P<copy_pc>0x[0-9a-f]+)\))?"
    r", store (?P<store_pc>0x[0-9a-f]+) \*/")
STORED = re.compile(
    r"const uint(8|16|32|64)_t updated_word = (nv_\w+_mem\1\(.*\)); /\* zero test at (0x[0-9a-f]+) \*/")
WRITEBACK = re.compile(
    r"/\* writeback r\[(\d+)\]\+(0x[0-9a-f]+)\.\.(0x[0-9a-f]+) "
    r"\((\d+) bytes, (\d+) stores\), r\[0\] to RET (0x[0-9a-f]+) on fallthrough \*/")
FIELD = re.compile(r"/\* field r\[(\d+)\]\+(0x[0-9a-f]+) \((\d+) bytes\) \*/")
RESULT = re.compile(r"/\* eax = (0x[0-9a-f]+) \(i32 (-?\d+)\), writeback (0x[0-9a-f]+)(?: if taken at (0x[0-9a-f]+))? \*/")
EXIT = ["default: s->status=2; goto nv_exit;", "}", "", "nv_exit: ;", "--f->depth;", "}"]


def unescape(comment):
    # module_emit::comment escapes every nonprintable byte and slash.
    return re.sub(rb"\\x([0-9a-f]{2})", lambda m: bytes([int(m[1], 16)]),
                  comment.encode("ascii")).decode("utf-8")


def writeback_report(steps, sites):
    blocks = {}
    results = []
    current = None
    for pc, label, line in steps:
        if label.endswith("_writeback"):
            note = WRITEBACK.search(line)
            if not note or current is not None or pc in blocks:
                raise ValueError("invalid writeback block")
            current = dict(pc=pc, base_register=int(note[1]), first=note[2], last=note[3],
                           size=int(note[4]), store_count=int(note[5]), return_pc=note[6],
                           fields=[], results=[])
            blocks[pc] = current
        if "_result_i32_" in label:
            note = RESULT.search(line)
            if not note or label.split("_result_i32_")[1] != note[2].replace("-", "neg"):
                raise ValueError("invalid result label")
            if int(note[1], 16) != int(note[2]) % (1 << 32):
                raise ValueError("inconsistent signed result")
            result = dict(pc=pc, eax=note[1], i32=int(note[2]))
            if note[4]:
                if int(note[4], 16) not in sites:
                    raise ValueError("missing conditional writeback edge")
                result["taken_at"] = note[4]
            results.append((note[3], result))
        for field in FIELD.finditer(line):
            if current is None or int(field[1]) != current["base_register"]:
                raise ValueError("unexpected writeback field")
            current["fields"].append(dict(pc=pc, offset=field[2], size=int(field[3])))
            if len(current["fields"]) == current["store_count"]:
                current = None
    for target, result in results:
        if target not in blocks:
            raise ValueError("unknown writeback target")
        blocks[target]["results"].append(result)
    for block in blocks.values():
        if int(block["return_pc"], 16) not in sites or len({r["eax"] for r in block["results"]}) < 2:
            raise ValueError("missing writeback exit or distinct results")
        start = cursor = int(block["first"], 16)
        for field in sorted(block["fields"], key=lambda f: int(f["offset"], 16)):
            if cursor != int(field["offset"], 16) or field["size"] == 0:
                raise ValueError("writeback fields overlap or have gaps")
            cursor += field["size"]
        if (cursor - start != block["size"] or cursor - 1 != int(block["last"], 16)
                or len(block["fields"]) != block["store_count"]):
            raise ValueError("writeback range mismatch")
    return list(blocks.values())


def profile_function(lines, start_line):
    header = HEADER.fullmatch(lines[0])
    if not header or not re.fullmatch(r"static void nv_fn_\w+\(struct nv_frame \*f\) \{", lines[1]):
        raise ValueError("invalid function header")
    resume = lines.index("nv_resume: ;")
    if lines[-len(EXIT):] != EXIT:
        raise ValueError("invalid resume footer")

    sites = {}
    steps = register_only = 0
    reasons = {"goto": None, "locals": None}
    loop_heads = []
    if_sites = []
    placed = []
    comparisons = []
    rechecks = set()
    refill_definitions = []
    writeback_steps = []
    current_pc = pending = delayed_branch = None
    step_gotos = resume_gotos = exit_gotos = budget_returns = 0
    for i in range(2, resume):
        line = lines[i]
        if match := STEP.fullmatch(line) or LEGACY_STEP.fullmatch(line):
            if (reasons["goto"] is not None and current_pc and lines[i - 1].startswith("if (")
                    and lines[i - 1].endswith(") {")):
                if_sites.append(dict(branch_pc=current_pc, first_pc=match[2]))
            current_pc = match[2]
            if match.re is STEP:
                budget_returns += 1
                notes = match[3]
            else:
                notes = lines[i + 1]
            if pending is not None:
                if "branch_pc" in pending:
                    raise ValueError("comparison passed its branch")
                if delayed_branch is not None and delayed_branch != current_pc:
                    if len(pending["intervening_pcs"]) >= 8:
                        raise ValueError("stored comparison spans too many steps")
                    pending["intervening_pcs"].append(current_pc)
                else:
                    pending["branch_pc"] = current_pc
            pc = int(current_pc, 16)
            label = match[1]
            if label is None:
                # Structured tails can repeat a checked step. Only its first
                # occurrence has a label and can be entered on resume.
                if pc not in sites or reasons["goto"] is not None or not line.endswith("{ return; }"):
                    raise ValueError("unexpected unlabelled step")
            else:
                if "_" in label or "/* field " in notes:
                    writeback_steps.append((current_pc, label, notes))
                sites.setdefault(pc, label)
            steps += 1
            if lines[i - 1] == "for (;;) {":
                loop_heads.append(match[2])
        elif line.startswith("if (nv_target !="):
            guard = TARGET_GUARD.fullmatch(line)
            step = STEP.fullmatch(lines[i + 1]) or LEGACY_STEP.fullmatch(lines[i + 1])
            keys = []
            j = i - 1
            while j > 1 and (key := SELECTOR_KEY.fullmatch(lines[j])):
                keys.append(int(key[1]))
                j -= 1
            if (not guard or not step or not step[1] or guard[1] != step[2]
                    or not keys or len(set(keys)) != len(keys)):
                raise ValueError("invalid placed case guard or first step")
            placed.append(dict(keys=keys[::-1], pc=step[2], label=step[1], line=start_line + i))
        elif match := re.fullmatch(r"/\* (goto|locals) fallback: (.*) \*/", line):
            reasons[match[1]] = unescape(match[2])
        elif match := re.fullmatch(r"/\* (\d+) register-only steps outside the direct CFG \*/", line):
            register_only = int(match[1])
        elif line == "nv_pending = -1;" or line.startswith("if (nv_pending) {"):
            if pending is None or "branch_pc" not in pending:
                raise ValueError("comparison consumed without a branch")
            if line.startswith("if "):
                for pc in [*pending.get("intervening_pcs", []), pending["branch_pc"]]:
                    rechecks.add(int(pc, 16))
                step_gotos += line.count("goto nv_step_")
                resume_gotos += line.count("goto nv_resume;")
                exit_gotos += line.count("goto nv_exit;")
            comparisons.append(pending)
            pending = delayed_branch = None
        elif line.startswith("nv_pending = "):
            if pending is not None or current_pc is None or not line.endswith(";"):
                raise ValueError("invalid comparison")
            pending = dict(pc=current_pc, line=start_line + i,
                           condition=line[len("nv_pending = "):-1])
            if match := ROLE.fullmatch(lines[i - 1]):
                operands = re.fullmatch(r"(\S+) (?:==|!=|[<>]=?) (\S+)", pending["condition"])
                if not operands or match["name"] not in operands.groups():
                    raise ValueError("inferred name and comparison disagree")
                pending["inferred_operand"] = {k: v for k, v in match.groupdict().items() if v is not None}
            elif match := STORED.fullmatch(lines[i - 1]):
                if pending["condition"] not in ("updated_word == 0", "updated_word != 0"):
                    raise ValueError("invalid stored comparison")
                pending.update(stored_result=match[2], intervening_pcs=[])
                delayed_branch = match[3]
            elif "updated_word" in pending["condition"]:
                raise ValueError("missing stored result")
        elif "/* zero test at " in line:
            if not STORED.fullmatch(line) or not lines[i + 1].startswith("nv_pending = updated_word "):
                raise ValueError("invalid stored result")
        elif "/* inferred:" in line:
            if not ROLE.fullmatch(line) or not lines[i + 1].startswith("nv_pending = "):
                raise ValueError("invalid inferred operand")
        elif match := DEFINITION.fullmatch(line):
            if current_pc is None:
                raise ValueError("definition before a step")
            refill_definitions.append(dict(pc=current_pc, line=start_line + i,
                                           name=match[1], register=int(match[2])))
        elif line.startswith(("nv_step_", "if (!nv_begin_step(", "/*")):
            raise ValueError(f"unsupported function marker {line!r}")
        else:
            step_gotos += line.count("goto nv_step_")
            resume_gotos += line.count("goto nv_resume;")
            exit_gotos += line.count("goto nv_exit;")

    if pending is not None:
        raise ValueError("unterminated comparison")
    for comparison in comparisons:
        role = comparison.get("inferred_operand")
        if role and any(int(role[key], 16) not in sites for key in ("load_pc", "store_pc")):
            raise ValueError("missing field access site")
        if role and "copy_pc" in role and int(role["copy_pc"], 16) not in sites:
            raise ValueError("missing field base copy")
    reloads = Counter()
    i = resume + 1
    while RELOAD.fullmatch(lines[i]):
        reloads[lines[i]] += 1
        i += 1
    defaults = i - resume - 1
    if lines[i] != "switch(s->pc) {":
        raise ValueError("missing resume switch")
    i += 1
    cases = {}
    inline = []
    while i < len(lines) - len(EXIT):
        case = CASE.fullmatch(lines[i])
        if not case or int(case[1]) in cases:
            raise ValueError("invalid or repeated resume case")
        check, label = case[2], case[3]
        i += 1
        if label is None:
            while RELOAD.fullmatch(lines[i]):
                reloads[lines[i]] += 1
                i += 1
            if check:
                raise ValueError("unexpected inline predicate")
            if RECHECK.fullmatch(lines[i]):
                check = lines[i]
                i += 1
            jump = JUMP.fullmatch(lines[i])
            if not jump:
                raise ValueError("expected resume jump")
            label = jump[1]
            i += 1
        else:
            inline.append(hex(int(case[1])))
        pc = int(case[1])
        if bool(check) != (pc in rechecks):
            raise ValueError(f"wrong resume predicate coverage at {pc:#x}")
        cases[pc] = label
    if not sites or sites != cases:
        raise ValueError("step sites and resume cases disagree")
    if len(inline) != (len(cases) if reasons["locals"] is not None else register_only):
        raise ValueError("register-only case count disagrees with fallback markers")
    direct = set(inline)
    for arm in placed:
        pc = arm["pc"]
        if pc not in direct or cases[int(pc, 16)] != arm["label"]:
            raise ValueError("placed case lacks a unique direct resume entry")
        direct.remove(pc)
    count = sum(reloads.values())
    hottest = [{"assignment": text, "copies": n}
               for text, n in reloads.most_common(5) if n > 1]
    return dict(name=unescape(header[1]), pc=header[2], start_line=start_line,
                locals_fallback=reasons["locals"], goto_fallback=reasons["goto"],
                lines=len(lines), steps=steps, duplicate_steps=steps - len(cases),
                register_only_steps=register_only, resume_cases=len(cases),
                resume_pcs_sha256=hashlib.sha256(
                    "".join(f"{pc}\n" for pc in sorted(cases)).encode("ascii")).hexdigest(),
                body_reloads=sum(bool(RELOAD.fullmatch(line)) for line in lines[:resume]),
                body_step_gotos=step_gotos, body_resume_gotos=resume_gotos,
                body_exit_gotos=exit_gotos, body_budget_returns=budget_returns,
                partial_loop_heads=loop_heads, partial_ifs=if_sites, placed_cases=placed,
                direct_comparisons=len(comparisons), comparisons=comparisons,
                refill_definitions=refill_definitions,
                writebacks=writeback_report(writeback_steps, sites),
                register_only_pcs=inline if register_only else [],
                resume_start_line=start_line + resume, resume_lines=i + 2 - resume,
                resume_defaults=defaults, resume_predicates=len(rechecks), most_repeated_reloads=hottest,
                resume_reloads=count, repeated_resume_reloads=count - len(reloads))


def profile(source):
    lines = source.decode("utf-8").splitlines()
    if ("#define _POSIX_C_SOURCE 200809L" not in lines[:1]
            or not any(line.startswith("#define NV_LOCAL_FRAME_DEPTH_CAP ") for line in lines)
            or not source.rstrip().endswith(b"    return result;\n}")):
        raise ValueError("expected complete module-locals-c output")
    functions = []
    for i, line in enumerate(lines):
        if line.startswith("/* function "):
            try:
                end = lines.index("}", i + 1)
                functions.append(profile_function([s.strip() for s in lines[i:end + 1]], i + 1))
            except (ValueError, IndexError) as error:
                raise ValueError(f"line {i + 1}: {error}") from error
    if not functions or len(functions) != lines.count("nv_resume: ;"):
        raise ValueError("missing function or resume marker")
    functions.sort(key=lambda row: -row["lines"])
    totals = {key: sum(row[key] for row in functions)
              for key in ("direct_comparisons", "body_reloads", "body_step_gotos", "body_resume_gotos", "body_exit_gotos",
                          "body_budget_returns", "lines", "steps", "duplicate_steps", "register_only_steps",
                          "resume_cases", "resume_lines", "resume_defaults", "resume_predicates",
                          "resume_reloads", "repeated_resume_reloads")}
    return dict(schema="nirvana-module-c-profile-v1", sha256=hashlib.sha256(source).hexdigest(),
                file_lines=len(lines), support_lines=len(lines) - totals["lines"],
                totals=totals, functions=functions)


def span(source, first, stop):
    """Select complete lines in emitted order, from first up to but excluding stop."""
    report = profile(source)
    lines = source.decode("utf-8").splitlines(keepends=True)
    boundaries = {first: [], stop: []}
    for fn in report["functions"]:
        for index in range(fn["start_line"] - 1, fn["resume_start_line"] - 1):
            line = lines[index].strip()
            if match := STEP.fullmatch(line) or LEGACY_STEP.fullmatch(line):
                pc = int(match[2], 16)
                if pc in boundaries:
                    boundaries[pc].append((index, fn))
    if any(len(matches) != 1 for matches in boundaries.values()):
        raise ValueError("span requires unique step labels at both PCs")
    (start, fn), = boundaries[first]
    (end, other), = boundaries[stop]
    if fn is not other or start >= end:
        raise ValueError("expected two labels in order in the same function")
    text = "".join(lines[start:end])
    pcs = [m[2] for line in lines[start:end]
           if (m := STEP.fullmatch(line.strip()) or LEGACY_STEP.fullmatch(line.strip()))]
    result = dict(schema="nirvana-module-c-span-v1", sha256=report["sha256"],
                  function=fn["name"], first=hex(first), stop=hex(stop),
                  start_line=start + 1, end_line=end, lines=end - start,
                  bytes=len(text.encode()), steps=len(pcs), pcs=pcs,
                  body_step_gotos=text.count("goto nv_step_"),
                  body_resume_gotos=text.count("goto nv_resume;"),
                  body_exit_gotos=text.count("goto nv_exit;"),
                  body_budget_returns=text.count("if (!nv_begin_step("),
                  flag_references=len(re.findall(r"\br\[(?:1[6-9]|20)\]", text)),
                  flag_assignments=len(re.findall(r"\br\[(?:1[6-9]|20)\]\s*=(?!=)", text)))
    return result, text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    region = parser.add_mutually_exclusive_group()
    for option, description in [("--span", "measure"), ("--excerpt", "print")]:
        region.add_argument(option, type=lambda pc: int(pc, 0), nargs=2, metavar=("FIRST", "STOP"),
                            help=f"{description} unedited lines in output order, excluding STOP")
    args = parser.parse_args()
    try:
        source = args.source.read_bytes()
        if args.span or args.excerpt:
            result, text = span(source, *(args.span or args.excerpt))
            if args.excerpt:
                print(text, end="")
                return
        else:
            result = profile(source)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
