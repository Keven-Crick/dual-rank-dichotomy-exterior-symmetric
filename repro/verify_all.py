#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fast offline check of this folder. Python 3.11 or later, standard library only; Lean is not needed.

    python3 -I -B verify_all.py

1. SHA256SUMS lists every file, and every digest is right.
2. checks.py computes with integers, exact fractions and prime residues only, and prints expected_output.json
   byte for byte: ten positive checks (P01 to P10) and ten mutated inputs refused (N01 to N10).
3. The Lean package is audited without running Lean: 204/204 public theorems in Audit.lean (169 imported
   verbatim from WedgeRank + 35 genuinely new in DualDichotomy), 68 private lemmas (32 + 36), zero external
   dependencies, zero forbidden tokens; every statement quoted in README.md matches the Lean sources.
4. source_edits.json: verifies comment-only code invariance across all edited Lean files, pre-edit line/file
   digests against the reference archive, and the lake-manifest.json name fix.
5. lean_mutants.json (10 paired twins + 12 false changes) and lean_verification_receipt.json agree with lean/.
6. Twenty-four single-fault damaged copies of these files, built in memory, are refused for the intended reason.

Nothing is written to this folder, so it may be read-only. Exit code 0 and a last line starting with
'VERDICT: PASS' mean success. Run verify.py --with-lean to also build and replay with Lean 4.37.0.
"""

import ast
import hashlib
import json
import re
import subprocess
import sys
import time
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
TOOLCHAIN = 'leanprover/lean4:v4.37.0'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
THEOREMS = {
    'WedgeRank/Field.lean': 100,
    'WedgeRank/LinAlg.lean': 11,
    'WedgeRank/ExactRank.lean': 9,
    'WedgeRank/KoszulBorderLB.lean': 33,
    'WedgeRank/ExactBorderUB.lean': 12,
    'WedgeRank.lean': 4,
    'DualDichotomy/NoRank1LB.lean': 18,
    'DualDichotomy/Sym0AndChar2.lean': 11,
    'DualDichotomy.lean': 6,
}
IMPORTED_FILES = {
    'WedgeRank/Field.lean',
    'WedgeRank/LinAlg.lean',
    'WedgeRank/ExactRank.lean',
    'WedgeRank/KoszulBorderLB.lean',
    'WedgeRank/ExactBorderUB.lean',
    'WedgeRank.lean',
}
NEW_FILES = {
    'DualDichotomy/NoRank1LB.lean',
    'DualDichotomy/Sym0AndChar2.lean',
    'DualDichotomy.lean',
}
IMPORTED_THEOREMS = 169
NEW_THEOREMS = 35
TOTAL_THEOREMS = 204
IMPORTED_PRIVATE = 32
NEW_PRIVATE = 36
PRIVATE = 68
NOT_IN_AUDIT = []
ISAS = ('aarch64', 'x86_64')
FORBIDDEN = re.compile(
    r'\b(sorry|sorryAx|admit|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|extern|csimp|opaque|ofReduceBool|'
    r'ofReduceNat|trustCompiler|skipKernelTC|set_option|run_cmd|run_meta|'
    r'initialize|Mathlib)\b'
)
COUNTS = {
    'positive': '10/10',
    'changed_inputs_refused': '10/10',
}
RECEIPT = 'lean_verification_receipt.json'


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_tree():
    return {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(ROOT.rglob('*')) if p.is_file()}


def load(tree, name):
    return json.loads(tree[name].decode('utf-8'))


# Each check takes the files as {path: bytes} and returns a list of problems -----------------------------------------


def check_manifest(tree):
    listed, problems = {}, []
    for line in tree['SHA256SUMS'].decode('utf-8').splitlines():
        digest, _, name = line.partition('  ')
        if not re.fullmatch(r'[0-9a-f]{64}', digest) or not name or name in listed:
            problems.append(f'bad line: {line[:90]}')
        listed[name] = digest
    files = set(tree) - {'SHA256SUMS'}
    problems += [f'missing: {n}' for n in sorted(set(listed) - files)] + [f'not listed: {n}' for n in sorted(files - set(listed))]
    return problems + [f'changed: {n}' for n in sorted(files & set(listed)) if sha256(tree[n]) != listed[n]]


def run_checks():
    cp = subprocess.run([sys.executable, '-I', '-B', str(ROOT / 'checks.py')], capture_output=True)
    return cp.returncode, cp.stdout


def check_output(tree, code, output):
    problems = [f'exit code {code}'] if code else []
    if output != tree['expected_output.json']:
        problems.append('the output is not expected_output.json')
    try:
        result = json.loads(output)
    except ValueError:
        return problems + ['the output is not JSON']
    if result.get('verdict') != 'PASS' or result.get('counts') != COUNTS:
        problems.append(f'verdict {result.get("verdict")}, counts {result.get("counts")}')
    return problems


def check_exact(tree):
    """checks.py has no floating-point or complex constant, no true division, and imports only exact arithmetic stdlib modules."""
    problems = []
    for node in ast.walk(ast.parse(tree['checks.py'].decode('utf-8'))):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            problems.append(f'line {node.lineno}: the floating-point number {node.value}')
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            problems.append(f'line {node.lineno}: a true division')
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
            problems += [f'line {node.lineno}: imports {n}' for n in names if n not in ('fractions', 'itertools', 'json', 'sys')]
        elif isinstance(node, ast.Name) and node.id in ('float', 'complex', 'round'):
            problems.append(f'line {node.lineno}: uses {node.id}')
    return problems


@lru_cache(maxsize=None)
def code_of(text):
    """Lean source without comments; block comments nest. Line breaks stay. (The package has no string literals.)"""
    out, depth, line = [], 0, False
    for part in re.split(r'(/-|-/|--(?!/)|\n)', text):
        if part == '\n':
            line = False
            out.append(part)
        elif line:
            continue
        elif part == '/-':
            depth += 1
        elif part == '-/' and depth:
            depth -= 1
        elif part == '--' and not depth:
            line = True
        elif not depth:
            out.append(part)
    return ''.join(out)


@lru_cache(maxsize=None)
def theorems_of(text):
    """The full names of the public theorems of a Lean file, and the number of private ones."""
    names, private, spaces = [], 0, []
    for line in code_of(text).splitlines():
        if m := re.match(r'namespace\s+(\S+)', line):
            spaces.append(m[1])
        elif (m := re.match(r'end\s+(\S+)\s*$', line)) and spaces and spaces[-1] == m[1]:
            spaces.pop()
        elif m := re.match(r'\s*(?:@\[[^\]]*\]\s*)*((?:\w+\s+)*?)(?:theorem|lemma)\s+([^\s(:{\[]+)', line):
            if 'private' in m[1]:
                private += 1
            else:
                names.append('.'.join(spaces + [m[2]]))
    return names, private


def lean_sources(tree):
    return {n[5:]: t.decode('utf-8') for n, t in tree.items() if n.startswith('lean/') and n.endswith('.lean')}


def all_theorems(tree):
    return [name for file, text in lean_sources(tree).items() if file != 'Audit.lean' for name in theorems_of(text)[0]]


def check_lean(tree):
    problems, sources = [], lean_sources(tree)
    modules = {n[:-5].replace('/', '.'): n for n in sources}
    if tree['lean/lean-toolchain'].decode().strip() != TOOLCHAIN:
        problems.append('lean-toolchain: not ' + TOOLCHAIN)
    manifest = load(tree, 'lean/lake-manifest.json')
    if manifest.get('packages') != [] or b'require' in tree['lean/lakefile.toml']:
        problems.append('the package has a dependency')
    if manifest.get('name') != 'dualdichotomy':
        problems.append(f'lake-manifest.json name is {manifest.get("name")!r}')
    imports = {}
    for name, text in sources.items():
        code = code_of(text)
        if '"' in code:
            problems.append(f'{name}: a string literal')
        problems += [f'{name}: forbidden token {m[0]}' for m in FORBIDDEN.finditer(code)]
        imports[name] = re.findall(r'^import\s+(\S+)', code, re.M)
        problems += [f'{name}: imports {i}' for i in imports[name] if i != 'Init' and i not in modules]
    reached, todo = set(), ['Audit']
    while todo:
        name = modules.get(todo.pop())
        if name and name not in reached:
            reached.add(name)
            todo += imports[name]
    problems += [f'{n}: not reached from Audit.lean' for n in sorted(set(sources) - reached)]
    declared, printed = all_theorems(tree), re.findall(r'^#print axioms (\S+)$', code_of(sources['Audit.lean']), re.M)
    if len(set(declared)) != len(declared) or len(set(printed)) != len(printed):
        problems.append('a theorem occurs twice')
    problems += [f'not in Audit.lean: {n}' for n in sorted(set(declared) - set(printed) - set(NOT_IN_AUDIT))]
    problems += [f'in Audit.lean but not declared: {n}' for n in sorted(set(printed) - set(declared))]
    counts = {n: len(theorems_of(t)[0]) for n, t in sources.items() if n != 'Audit.lean'}
    imported_n = sum(counts.get(f, 0) for f in IMPORTED_FILES)
    new_n = sum(counts.get(f, 0) for f in NEW_FILES)
    if counts != THEOREMS or imported_n != IMPORTED_THEOREMS or new_n != NEW_THEOREMS or len(printed) != TOTAL_THEOREMS:
        problems.append(f'numbers of theorems: {counts}, imported={imported_n}, new={new_n}, {len(printed)} in Audit.lean')
    priv_imp = sum(theorems_of(sources[f])[1] for f in IMPORTED_FILES if f in sources)
    priv_new = sum(theorems_of(sources[f])[1] for f in NEW_FILES if f in sources)
    if (priv_imp, priv_new) != (IMPORTED_PRIVATE, NEW_PRIVATE) or priv_imp + priv_new != PRIVATE:
        problems.append(f'private theorems: {priv_imp} imported + {priv_new} new')
    return problems


def check_statements(tree):
    """Every definition and statement in a Lean block of README.md appears verbatim in lean/, up to whitespace."""
    code = ' '.join(' '.join(code_of(t) for t in lean_sources(tree).values()).split())
    quoted = [
        ' '.join(part.split())
        for block in re.findall(r'^```lean\n(.*?)^```', tree['README.md'].decode('utf-8'), re.M | re.S)
        for part in block.split('\n\n')
    ]
    return [f'README.md quotes something else: {q[:80]}' for q in quoted if q not in code] + (
        [] if len(quoted) >= 6 else ['README.md quotes too few statements']
    )


def check_edits(tree):
    """Verify source_edits.json: every edited Lean line is strictly inside a comment with unchanged
    sha256_without_comments, every unredacted file reconstructs sha256_before verbatim, and
    lake-manifest.json changes only the package name (preserving packages = [])."""
    edits, problems = load(tree, 'source_edits.json'), []
    files = {n[5:]: t for n, t in tree.items() if n.startswith('lean/')}
    meta = edits.get('metadata_edits', {})
    sets = (set(edits['unchanged']), set(edits['edited']), set(meta))
    if (
        sets[0] | sets[1] | sets[2] != set(files)
        or (sets[0] & sets[1])
        or (sets[0] & sets[2])
        or (sets[1] & sets[2])
        or sorted(edits['archive']['order']) != sorted(files)
    ):
        return ['the listed files are not the files of lean/']
    if not re.fullmatch(r'[0-9a-f]{64}', edits['archive'].get('sha256', '')):
        problems.append('invalid reference archive SHA-256')
    problems += [f'{n}: not the file of the reference runs' for n, digest in edits['unchanged'].items() if sha256(files[n]) != digest]
    for name, e in edits['edited'].items():
        if not name.endswith('.lean'):
            problems.append(f'{name}: non-Lean file listed under edited')
            continue
        now = files[name].decode('utf-8')
        if sha256(now.encode('utf-8')) != e['sha256_now']:
            problems.append(f'{name}: sha256_now mismatch')
        code_now = code_of(now)
        if sha256(code_now.encode('utf-8')) != e['sha256_without_comments']:
            problems.append(f'{name}: the code differs from the reference runs, not only the comments')
        lines = now.split('\n')
        code_lines = code_now.split('\n')
        has_redacted = False
        rebuilt = list(lines)
        for k in e['lines']:
            idx = k['line'] - 1
            if idx < 0 or idx >= len(lines) or lines[idx] != k['now']:
                problems.append(f'{name}: line {k["line"]} is not as listed')
                continue
            if code_lines[idx].strip() != '':
                problems.append(f'{name}: line {k["line"]} contains non-comment code')
            if 'before' in k:
                if k['now'] == k['before']:
                    problems.append(f'{name}: line {k["line"]} has identical before and now')
                rebuilt[idx] = k['before']
            elif 'before_sha256' in k:
                has_redacted = True
                if not re.fullmatch(r'[0-9a-f]{64}', k['before_sha256']) or k['before_sha256'] == sha256(k['now'].encode('utf-8')):
                    problems.append(f'{name}: line {k["line"]} has invalid before_sha256')
            else:
                problems.append(f'{name}: line {k["line"]} missing before / before_sha256')
        if not has_redacted:
            before = '\n'.join(rebuilt)
            if code_of(before) != code_now:
                problems.append(f'{name}: the code differs from the reference runs, not only the comments')
            if sha256(before.encode('utf-8')) != e['sha256_before']:
                problems.append(f'{name}: undoing the edits does not give the file of the reference runs')
    for name, e in meta.items():
        if name != 'lake-manifest.json':
            problems.append(f'{name}: unexpected metadata edit')
            continue
        now = files[name].decode('utf-8')
        lines = now.split('\n')
        for k in e['lines']:
            if k['line'] < 1 or k['line'] > len(lines) or lines[k['line'] - 1] != k['now'] or k['now'] == k['before']:
                problems.append(f'{name}: line {k["line"]} is not as listed')
            else:
                lines[k['line'] - 1] = k['before']
        before = '\n'.join(lines)
        try:
            jb, jn = json.loads(before), json.loads(now)
            if jb.get('packages') != [] or jn.get('packages') != [] or {k: v for k, v in jb.items() if k != 'name'} != {k: v for k, v in jn.items() if k != 'name'}:
                problems.append(f'{name}: metadata edit changed more than package name')
        except ValueError:
            problems.append(f'{name}: invalid JSON')
        if (sha256(before.encode('utf-8')), sha256(now.encode('utf-8'))) != (e['sha256_before'], e['sha256_now']):
            problems.append(f'{name}: undoing the metadata edit does not give the file of the reference runs')
    return problems


def check_mutants(tree):
    data, declared = load(tree, 'lean_mutants.json'), set(all_theorems(tree))
    mutants, problems = data['mutants'], []
    words = lambda text: code_of(text).split()
    if [m['id'] for m in mutants] != [f'M{k:02d}' for k in range(1, 13)] or any('false_because' not in m for m in mutants):
        problems.append('not the twelve false changes M01 to M12')
    paired_ids = [m['id'] for m in mutants if 'text' in m]
    source_ids = [m['id'] for m in mutants if 'file' in m]
    if paired_ids != [f'M{k:02d}' for k in range(1, 11)] or source_ids != ['M11', 'M12']:
        problems.append('expected ten paired tests M01..M10 and two source mutants M11..M12')
    for m in mutants:
        if 'text' in m:
            short = m['uses'].removeprefix('DualDichotomy.').removeprefix('WedgeRank.')
            applies = (
                '<?>' in m['text']
                and words(m['accepted_with']) != words(m['refused_with'])
                and m['uses'] in declared
                and short in m['text']
                and bool(m.get('message'))
                and bool(m.get('twin_id'))
            )
        else:
            text = tree.get('lean/' + m['file'], b'').decode('utf-8')
            applies = (
                text.count(m['old']) == 1
                and words(m['old']) != words(m['new'])
                and bool(re.search(rf'(?:private\s+)?theorem\s+{re.escape(m["breaks"])}\b', code_of(text)))
            )
        if not applies:
            problems.append(f'{m["id"]} does not apply')
    return problems


def sums_digest(package):
    """One digest for a set of files: SHA-256 of the sorted lines 'digest  ./name' as printed by sha256sum."""
    return sha256(''.join(f'{d}  ./{n}\n' for n, d in sorted(package.items(), key=lambda kv: ('./' + kv[0]).encode())).encode())


def package_of(tree):
    return {n[5:]: sha256(t) for n, t in tree.items() if n.startswith('lean/')}


def check_receipt(tree):
    rec, problems, package = load(tree, RECEIPT), [], package_of(tree)
    for key, want in dict(
        disposition='VERIFIED',
        verdict='PASS',
        exit_code=0,
        complete=True,
        toolchain=TOOLCHAIN,
        dependencies=[],
        nonstandard_axioms=[],
        forbidden_tokens_in_code=[],
        total_theorems=TOTAL_THEOREMS,
        imported_theorems=IMPORTED_THEOREMS,
        new_theorems=NEW_THEOREMS,
        audited_count=TOTAL_THEOREMS,
        in_audit_lean=TOTAL_THEOREMS,
        not_in_audit_lean=NOT_IN_AUDIT,
        private_theorems=PRIVATE,
        imported_private_theorems=IMPORTED_PRIVATE,
        new_private_theorems=NEW_PRIVATE,
        theorems_by_file=THEOREMS,
        leanchecker_fresh_pass=True,
    ).items():
        if rec.get(key) != want:
            problems.append(f'{key} is {rec.get(key)!r}')
    if sorted(rec['axioms']) != sorted(all_theorems(tree)):
        problems.append('the theorems are not those of the package')
    problems += [f'{n} uses {sorted(set(used) - AXIOMS)}' for n, used in rec['axioms'].items() if not set(used) <= AXIOMS]
    if rec['sources_sha256'] != package:
        problems.append('the digests of the sources are not those of the package')
    runs, local, replay, export = (
        rec['reference_runs'],
        rec['local_run'],
        rec['replay_of_these_files'],
        rec['comment_edits_checked_by_export'],
    )
    if (
        sorted(r['isa'] for r in runs) != list(ISAS)
        or len({r['digest'] for r in runs}) != 1
        or {r['archive_sha256'] for r in runs} != {load(tree, 'source_edits.json')['archive']['sha256']}
    ):
        problems.append('no pair of reference runs on x86_64 and aarch64 with one digest and one archive')
    for r in [*runs, local, *replay['runs']]:
        fresh = r['leanchecker_fresh']
        if (
            r['verdict'] != 'PASS'
            or r['theorems_audited'] != TOTAL_THEOREMS
            or fresh['exit_code'] != 0
            or not fresh['wall_s'] > 0
            or r['changes_refused'] != '12/12'
            or r['twins_accepted'] != '10/10'
        ):
            problems.append(f'a run on {r["isa"]} did not pass')
    for r in [local, *replay['runs']]:
        if r['sources_sha256_of_sums'] != sums_digest(package) or r['lean_mutants_sha256'] != sha256(tree['lean_mutants.json']):
            problems.append(f'the run on {r["isa"]} was made on other files')
    missing = sorted(set(ISAS) - {r['isa'] for r in replay['runs']})
    want_status = 'complete' if not missing else ('partial' if replay['runs'] else 'pending')
    if (
        replay['missing'] != missing
        or replay['status'] != want_status
        or len({r['digest'] for r in [local, *replay['runs']]}) > 1
    ):
        problems.append(
            f'replay of these files: {replay["status"]}, but the runs of {missing} are missing'
            if missing
            else 'replay of these files: the runs do not agree'
        )
    if (
        export['export_sha256_before'] != export['export_sha256_after']
        or export['second_kernel']['type_errors'] != 0
    ):
        problems.append('the exports before and after the edits differ, or the second kernel found an error')
    return problems


# Single-fault damaged-copy controls (24 fail-closed controls) --------------------------------------------------------


def replace(name, old, new):
    def change(tree):
        text = tree[name].decode('utf-8')
        if text.count(old) < 1:
            raise SystemExit(f'control: {old!r} is not in {name}')
        tree[name] = text.replace(old, new, 1).encode('utf-8')

    return change


def edit_json(name, change):
    def apply(tree):
        data = load(tree, name)
        change(data)
        tree[name] = json.dumps(data, indent=1, ensure_ascii=False).encode('utf-8')

    return apply


def flip_digest(tree):
    lines = tree['SHA256SUMS'].decode().splitlines()
    k = next(i for i, line in enumerate(lines) if line.endswith('  lean/Audit.lean'))
    lines[k] = ('1' if lines[k][0] == '0' else '0') + lines[k][1:]
    tree['SHA256SUMS'] = '\n'.join(lines).encode()


def both(*changes):
    def change(tree):
        for c in changes:
            c(tree)

    return change


def no_edit_in(name):
    def change(edits):
        edits['unchanged'][name] = edits['edited'].pop(name)['sha256_before']

    return edit_json('source_edits.json', change)


ROOT_FILE = 'lean/DualDichotomy.lean'
SYM_FILE = 'lean/DualDichotomy/Sym0AndChar2.lean'
LB_FILE = 'lean/DualDichotomy/NoRank1LB.lean'
HEAD = 'DualDichotomy.dual_characteristic_dichotomy_all_n'

CONTROLS = [
    ('SHA256SUMS with one digit changed', flip_digest, check_manifest, 'changed: lean/Audit.lean'),
    ('a file that SHA256SUMS does not list', lambda t: t.update({'extra.txt': b'x'}), check_manifest, 'not listed: extra.txt'),
    (
        'expected_output.json with wrong char-2 border rank for n = 4',
        replace('expected_output.json', '"wedge_border_char_2": 7', '"wedge_border_char_2": 8'),
        None,
        'the output is not expected_output.json',
    ),
    ('checks.py with a floating-point number', replace('checks.py', 'Fraction(1, 4)', '0.25'), check_exact, 'the floating-point number 0.25'),
    (
        'a theorem proved by sorry and printed in Audit.lean',
        both(
            replace(ROOT_FILE, '\nend DualDichotomy\n', '\ntheorem extra : False := by sorry\n\nend DualDichotomy\n'),
            lambda t: t.update({'lean/Audit.lean': t['lean/Audit.lean'] + b'#print axioms DualDichotomy.extra\n'}),
        ),
        check_lean,
        'forbidden token sorry',
    ),
    ('an axiom', replace(ROOT_FILE, '\nend DualDichotomy\n', '\naxiom extra : False\n\nend DualDichotomy\n'), check_lean, 'forbidden token axiom'),
    (
        'Audit.lean without the master dichotomy theorem',
        replace('lean/Audit.lean', f'#print axioms {HEAD}\n', ''),
        check_lean,
        f'not in Audit.lean: {HEAD}',
    ),
    (
        'a public theorem that Audit.lean does not print',
        replace(SYM_FILE, 'private theorem sym0_four_term_identity', 'theorem sym0_four_term_identity'),
        check_lean,
        'not in Audit.lean: DualDichotomy.sym0_four_term_identity',
    ),
    (
        'a dependency in lake-manifest.json',
        edit_json('lean/lake-manifest.json', lambda d: d['packages'].append({'name': 'other'})),
        check_lean,
        'the package has a dependency',
    ),
    (
        'README.md with a tightened false lower bound',
        replace('README.md', 'HasBorderRankM T r) : m + 1 ≤ r', 'HasBorderRankM T r) : m + 2 ≤ r'),
        check_statements,
        'README.md quotes something else',
    ),
    (
        'a changed statement in a file with edited comments',
        replace(
            LB_FILE,
            'choose2 n + 1 ≤ r := by',
            'choose2 n + 2 ≤ r := by',
        ),
        check_edits,
        'the code differs from the reference runs',
    ),
    (
        'a changed definition in an unedited file',
        replace('lean/WedgeRank/ExactRank.lean', 'coord.2 = p.i then -(1 : F)', 'coord.2 = p.i then (1 : F)'),
        check_edits,
        'WedgeRank/ExactRank.lean: not the file of the reference runs',
    ),
    (
        'source_edits.json omitting an edited file',
        no_edit_in('DualDichotomy/Sym0AndChar2.lean'),
        check_edits,
        'DualDichotomy/Sym0AndChar2.lean: not the file of the reference runs',
    ),
    (
        'source_edits.json with a wrong earlier comment line in synced WedgeRank.lean',
        edit_json('source_edits.json', lambda d: d['edited']['WedgeRank.lean']['lines'][0].update(before='1. something else')),
        check_edits,
        'undoing the edits does not give the file of the reference runs',
    ),
    (
        'source_edits.json with corrupted lake-manifest.json edit',
        edit_json('source_edits.json', lambda d: d['metadata_edits']['lake-manifest.json']['lines'][0].update(before=' "name": "other",')),
        check_edits,
        'undoing the metadata edit does not give the file of the reference runs',
    ),
    (
        'lean_mutants.json with a paired change that changes nothing',
        edit_json('lean_mutants.json', lambda d: d['mutants'][0].update(refused_with=d['mutants'][0]['accepted_with'])),
        check_mutants,
        'M01 does not apply',
    ),
    (
        'lean_mutants.json with a source change in a comment only',
        edit_json('lean_mutants.json', lambda d: d['mutants'][10].update(new=d['mutants'][10]['old'] + ' -- changed')),
        check_mutants,
        'M11 does not apply',
    ),
    ('a receipt with verdict FAIL', edit_json(RECEIPT, lambda d: d.update(verdict='FAIL')), check_receipt, "verdict is 'FAIL'"),
    (
        'a receipt in which a theorem uses sorryAx',
        edit_json(RECEIPT, lambda d: d['axioms'][HEAD].append('sorryAx')),
        check_receipt,
        f"{HEAD} uses ['sorryAx']",
    ),
    (
        'a receipt for another Audit.lean',
        edit_json(RECEIPT, lambda d: d['sources_sha256'].update({'Audit.lean': '0' * 64})),
        check_receipt,
        'the digests of the sources are not those of the package',
    ),
    (
        'a receipt without the aarch64 reference run',
        edit_json(RECEIPT, lambda d: d['reference_runs'].pop()),
        check_receipt,
        'no pair of reference runs',
    ),
    (
        'a receipt with a failed leanchecker run',
        edit_json(RECEIPT, lambda d: d['reference_runs'][1]['leanchecker_fresh'].update(exit_code=1)),
        check_receipt,
        'a run on aarch64 did not pass',
    ),
    (
        'a receipt that marks a missing replay complete',
        edit_json(
            RECEIPT, lambda d: d['replay_of_these_files'].update(status='complete', missing=[], runs=d['replay_of_these_files']['runs'][:1])
        ),
        check_receipt,
        'replay of these files: complete, but the runs of',
    ),
    (
        'a receipt inflating new_theorems to 204',
        edit_json(RECEIPT, lambda d: d.update(new_theorems=204)),
        check_receipt,
        'new_theorems is 204',
    ),
]


# Driver --------------------------------------------------------------------------------------------------------------


def say(problems, good, name):
    print(f'PASS  {good}' if not problems else f'FAIL  {name}: ' + '; '.join(problems[:5]), flush=True)
    return not problems


def run_all():
    tree = read_tree()
    if not say(check_manifest(tree), f'SHA256SUMS: {len(tree) - 1} files, none missing, changed or unlisted', 'SHA256SUMS'):
        return False
    t = time.monotonic()
    code, output = run_checks()
    ok = say(
        check_exact(tree) + check_output(tree, code, output),
        f'checks.py: 10/10 positive, 10/10 mutated inputs refused; exact arithmetic; '
        f'output SHA-256 {sha256(output)[:16]}.. as expected ({time.monotonic() - t:.1f} s)',
        'checks.py',
    )
    ok &= say(
        check_lean(tree) + check_statements(tree),
        'Lean sources: 204/204 public theorems in Audit.lean (169 imported from WedgeRank + 35 new in DualDichotomy), '
        '68 private (32 + 36); zero dependencies, zero forbidden tokens; README.md quotes match sources',
        'Lean sources',
    )
    edits = load(tree, 'source_edits.json')
    ok &= say(
        check_edits(tree),
        f'source_edits.json: {sum(len(e["lines"]) for e in edits["edited"].values())} comment lines in {len(edits["edited"])} Lean files '
        f'plus {len(edits.get("metadata_edits", {}))} lake-manifest.json name fix verified against reference archive '
        f'SHA-256 {edits["archive"]["sha256"][:16]}.. (0 code changes)',
        'source_edits.json',
    )
    ok &= say(check_mutants(tree), 'lean_mutants.json: 12/12 false changes (10 paired twins + 2 source mutants), each applies', 'lean_mutants.json')
    replay = load(tree, RECEIPT)['replay_of_these_files']
    done_isas = sorted(r['isa'] for r in replay['runs'])
    replay_msg = (
        'complete on x86_64 and aarch64'
        if replay['status'] == 'complete'
        else (
            f'partial ({", ".join(done_isas)} passed; pending: {", ".join(replay["missing"])})'
            if done_isas
            else 'pending: ' + ', '.join(replay['missing'])
        )
    )
    ok &= say(
        check_receipt(tree),
        'lean_verification_receipt.json: agrees with sources; dual-ISA leanchecker --fresh passed on reference archive '
        'and local x86_64 passed on these files (x86_64-only byte-identical lean4export + 0 nanoda errors); replay of these files '
        + replay_msg,
        RECEIPT,
    )
    missed = []
    for what, change, check, reason in CONTROLS:
        copy = dict(tree)
        change(copy)
        problems = check(copy) if check else check_output(copy, code, output)
        if not any(reason in p for p in problems):
            missed.append(f'not refused as intended: {what}')
    return say(missed, f'controls: {len(CONTROLS)}/{len(CONTROLS)} damaged copies refused, each for the intended reason', 'controls') and ok


def main():
    if len(sys.argv) > 1:
        print(__doc__)
        return 2
    t = time.monotonic()
    ok = run_all()
    print(f'VERDICT: {"PASS" if ok else "FAIL"} ({time.monotonic() - t:.1f} s)')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
