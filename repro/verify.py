#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Full offline check of this folder. Python 3.11 or later, standard library only.

    python3 -I -B verify.py                                    the checks of verify_all.py
    python3 -I -B verify.py --with-lean                        and Lean 4.37.0, found on PATH
    python3 -I -B verify.py --with-lean --toolchain DIR        and Lean 4.37.0 from DIR/bin (unpacked release or elan shim)
    python3 -I -B verify.py --with-lean --out FILE             and writes what was found to FILE, as JSON

With Lean, in a temporary copy of lean/:

1. lake --wfail build WedgeRank DualDichotomy Audit (a warning is an error);
2. the axioms of all 204 public theorems (169 imported + 35 new) printed by Audit.lean match lean_verification_receipt.json;
3. lake env leanchecker -v --fresh Audit: the kernel replays every declaration again, Init included;
4. leanchecker refuses two failures that a plain build and axiom listing miss: a false theorem planted with the kernel
   switched off (border rank of wedge_4 over F_2 at most 6, deriving False with standard axioms only), and a damaged
   compiled .olean file;
5. all 10 paired twins (T01 to T10) compile with exit code 0, and all 12 false changes in lean_mutants.json (M01 to M10
   paired + M11 to M12 source proof mutants) are refused, each for its intended reason.

lean and lake may come from elan if leanprover/lean4:v4.37.0 is already installed; nothing is downloaded. Environment
variables ELAN_TOOLCHAIN, LEAN_PATH, and LEAN_SYSROOT are stripped before resolving lean --print-prefix inside lean/.
All steps need up to 2.5 GB of memory and 2 to 4 minutes on an idle machine. LEAN_NUM_THREADS is respected (default 2).
Nothing is written inside this folder, so it may be read-only. Exit code 0 and a last line starting with 'VERDICT: PASS'
mean success.
"""

import argparse
import hashlib
import importlib.util
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location('verify_all', Path(__file__).resolve().with_name('verify_all.py'))
va = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(va)
LEAN = va.ROOT / 'lean'  # lean-toolchain lives here, so elan resolves v4.37.0 in this directory

PLANTED = '''import Lean
import DualDichotomy
open Lean WedgeRank DualDichotomy

def Claim : Prop := HasBorderRank 4 (wedgeTensor (F := GF2) 4) 6

run_cmd Elab.Command.liftCoreM <| withOptions (debug.skipKernelTC.set · true) <|
  addDecl (.thmDecl { name := `planted, levelParams := [], type := mkConst ``Claim, value := mkConst ``True.intro })

theorem contradiction : False :=
  absurd ((wedge_char2_exact_border_rank_all_n gf2_charEqTwo 4 (by omega)).2 6 planted) (by decide)

#print axioms contradiction
'''


def writable_copy(source, target):
    """Copy files without source permissions so a read-only 0555/0444 source becomes a writable temp copy."""
    shutil.copytree(source, target, copy_function=shutil.copyfile, ignore=shutil.ignore_patterns('.lake'))
    for p in [target, *target.rglob('*')]:
        p.chmod(0o700 if p.is_dir() else 0o600)


def axioms_in(text):
    found = {m[1]: sorted(a.strip() for a in m[2].split(',')) for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text)}
    return found | {m[1]: [] for m in re.finditer(r"'(\S+)' does not depend on any axioms", text)}


def tail(text):
    return ' | '.join(text.strip().splitlines()[-4:])[-500:]


class Lean:
    """One Lean 4.37.0 toolchain and one temporary copy of the package."""

    def __init__(self, toolchain, work_root):
        self.env = dict(os.environ, NO_COLOR='1')
        for var in ('ELAN_TOOLCHAIN', 'LEAN_PATH', 'LEAN_SYSROOT'):
            self.env.pop(var, None)
        self.env.setdefault('LEAN_NUM_THREADS', '2')
        self.work, self.seconds, self.found = work_root / 'lean', {}, {}
        self.toolchain = toolchain
        self.toolchain_bin = None
        if toolchain is not None and str(toolchain).strip():
            tpath = Path(toolchain).expanduser().resolve()
            self.toolchain_bin = tpath / 'bin' if (tpath / 'bin').is_dir() else tpath

    def run(self, *command, cwd=None):
        t = time.monotonic()
        try:
            cp = subprocess.run(
                command, cwd=cwd or self.work, env=self.env, capture_output=True, text=True, encoding='utf-8', errors='replace'
            )
        except FileNotFoundError:
            return 127, f'{command[0]}: not found', 0.0
        return cp.returncode, cp.stdout + cp.stderr, time.monotonic() - t

    def compile(self, name, text, *options):
        """Compile one extra file next to the built package."""
        path = self.work / name
        path.write_text(text, encoding='utf-8')
        try:
            code, out, _ = self.run('lake', 'env', 'lean', *options, name)
        finally:
            if path.exists():
                path.unlink()
        return code, out

    def find(self):
        """Resolve Lean 4.37.0 inside lean/ (where lean-toolchain lives) even if --toolchain points to an elan shim."""
        lean_exe = 'lean'
        if self.toolchain is not None:
            if not str(self.toolchain).strip():
                return ['--toolchain directory is empty']
            tbin = self.toolchain_bin
            if not tbin or not all((tbin / p).is_file() and os.access(tbin / p, os.X_OK) for p in ('lean', 'lake')):
                return [f'--toolchain {self.toolchain!r} does not contain executable lean and lake (checked {tbin})']
            self.env['PATH'] = str(tbin) + os.pathsep + self.env.get('PATH', '')
            lean_exe = str(tbin / 'lean')
        code, version, _ = self.run(lean_exe, '--version', cwd=LEAN)
        if code or 'version 4.37.0' not in version:
            return [
                'Lean 4.37.0 not found; use --toolchain DIR or put lean and lake on PATH: ' + (version.strip() or f'exit code {code}')[:300]
            ]
        code, prefix, _ = self.run(lean_exe, '--print-prefix', cwd=LEAN)
        folder = Path(prefix.strip()) / 'bin'
        if code or not all((folder / p).is_file() and os.access(folder / p, os.X_OK) for p in ('lean', 'lake', 'leanchecker')):
            return ['lean, lake and leanchecker are not executable in ' + str(folder)]
        self.env['PATH'] = str(folder) + os.pathsep + self.env['PATH']
        self.found['lean_version'] = version.strip()
        return []

    def build(self):
        writable_copy(LEAN, self.work)
        code, out, self.seconds['build'] = self.run('lake', '--wfail', 'build', 'WedgeRank', 'DualDichotomy', 'Audit')
        return [] if code == 0 and 'warning' not in out.lower() else [tail(out)]

    def axioms(self, receipt):
        code, out, _ = self.run('lake', 'env', 'lean', 'Audit.lean')
        used = axioms_in(out)
        self.found['theorems_audited'] = len(used)
        self.found['axioms_sha256'] = va.sha256(json.dumps(used, sort_keys=True).encode())
        same = (
            code == 0
            and len(used) == va.TOTAL_THEOREMS
            and used == {n: sorted(a) for n, a in receipt['axioms'].items()}
            and all(set(a) <= va.AXIOMS for a in used.values())
        )
        return [] if same else [f'{len(used)} theorems; {tail(out)}']

    def replay(self):
        code, out, self.seconds['leanchecker_fresh'] = self.run('lake', 'env', 'leanchecker', '-v', '--fresh', 'Audit')
        return [] if code == 0 and 'with --fresh' in out else [f'exit code {code}: {tail(out)}']

    def planted(self):
        """A false theorem that bypassed the kernel: build and axioms look clean, leanchecker must refuse it."""
        compiled = self.work / '.lake/build/lib/lean/Planted.olean'
        code, out = self.compile('Planted.lean', PLANTED, '-o', str(compiled))
        if code or not set(axioms_in(out).get('contradiction', ['?'])) <= va.AXIOMS:
            return ['the false theorem could not be planted: ' + tail(out)]
        code, out, _ = self.run('lake', 'env', 'leanchecker', 'Planted')
        if compiled.exists():
            compiled.unlink()
        return [] if code and 'planted' in out else [f'leanchecker accepted a false theorem: exit code {code}: {tail(out)}']

    def damaged(self):
        compiled = self.work / '.lake/build/lib/lean/DualDichotomy/Sym0AndChar2.olean'
        data = compiled.read_bytes()
        compiled.unlink()
        compiled.write_bytes(bytes(16) + data[16:])
        code, out, _ = self.run('lake', 'env', 'leanchecker', '-v', '--fresh', 'Audit')
        compiled.write_bytes(data)
        return [] if code and 'Sym0AndChar2' in out else [f'leanchecker accepted a damaged file: exit code {code}: {tail(out)}']

    def mutants(self):
        t, problems, data = time.monotonic(), [], va.load({'m': (va.ROOT / 'lean_mutants.json').read_bytes()}, 'm')
        twins_total, twins_ok, refused_ok = 0, 0, 0
        for m in data['mutants']:
            if 'text' in m:
                twins_total += 1
                good, out = self.compile('Pair.lean', data['begins_with'] + m['text'].replace('<?>', m['accepted_with']))
                if good:
                    problems.append(f'{m["id"]} ({m["twin_id"]}): accepted twin was refused: {tail(out)}')
                else:
                    twins_ok += 1
                code, out = self.compile('Pair.lean', data['begins_with'] + m['text'].replace('<?>', m['refused_with']))
                right = m['message'] in out
            else:
                changed = (self.work / m['file']).read_text(encoding='utf-8').replace(m['old'], m['new'], 1)
                code, out = self.compile('Changed.lean', changed)
                line = re.search(r'^Changed\.lean:(\d+):\d+: error: ', out, re.M)
                thms_before = (
                    re.findall(r'^(?:@\[[^\]]*\]\s*)*(?:private\s+)?theorem\s+(\S+)', '\n'.join(changed.splitlines()[: int(line[1])]), re.M)
                    if line
                    else []
                )
                right = bool(thms_before) and thms_before[-1] == m['breaks']
            if code == 0 or 'error: ' not in out or not right:
                problems.append(f'{m["id"]} not refused for its intended reason: exit code {code}: {tail(out)}')
            else:
                refused_ok += 1
        self.seconds['changes'] = time.monotonic() - t
        self.found['twins_accepted'] = f'{twins_ok}/{twins_total}'
        self.found['changes_refused'] = f'{refused_ok}/{len(data["mutants"])}'
        return problems


def with_lean(toolchain, found):
    receipt = json.loads((va.ROOT / va.RECEIPT).read_text(encoding='utf-8'))
    work_root = Path(tempfile.mkdtemp(prefix='dual-dichotomy-lean-'))
    try:
        x = Lean(toolchain, work_root)
        x.found = found
        if not va.say(x.find(), found.get('lean_version', ''), 'Lean') or not va.say(
            x.build(), f'lake --wfail build WedgeRank DualDichotomy Audit ({x.seconds["build"]:.0f} s)', 'lake --wfail build'
        ):
            return False
        ok = va.say(
            x.axioms(receipt),
            f'axioms of all {found["theorems_audited"]}/{va.TOTAL_THEOREMS} theorems in Audit.lean match the receipt',
            'axioms',
        )
        ok &= va.say(
            x.replay(),
            f'lake env leanchecker -v --fresh Audit: exit code 0 ({x.seconds["leanchecker_fresh"]:.0f} s)',
            'leanchecker --fresh',
        )
        ok &= va.say(
            x.planted(),
            'leanchecker refuses a false theorem planted with the kernel switched off; build and axioms had not shown it',
            'planted theorem',
        )
        ok &= va.say(x.damaged(), 'leanchecker refuses a damaged .olean file', 'damaged file')
        ok &= va.say(
            x.mutants(),
            f'lean_mutants.json: {found.get("changes_refused")} false changes refused, each for its reason; '
            f'{found.get("twins_accepted")} paired twins accepted ({x.seconds["changes"]:.0f} s)',
            'lean_mutants.json',
        )
        found['seconds'] = {k: round(s, 3) for k, s in x.seconds.items()}
        return ok
    finally:
        for p in work_root.rglob('*'):
            if p.is_dir():
                try:
                    p.chmod(0o700)
                except OSError:
                    pass
        shutil.rmtree(work_root, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--with-lean', action='store_true', help='also build and check the Lean package')
    ap.add_argument('--toolchain', metavar='DIR', help='Lean 4.37.0 release directory (or elan shim directory)')
    ap.add_argument('--out', metavar='FILE', type=Path, help='with --with-lean: write the results to FILE as JSON')
    args = ap.parse_args()
    if (args.toolchain is not None or args.out is not None) and not args.with_lean:
        ap.error('--toolchain and --out need --with-lean')
    t, found = time.monotonic(), {}
    ok = va.run_all()
    if args.with_lean:
        ok = with_lean(args.toolchain, found) and ok
    else:
        print('SKIP  Lean (run with --with-lean)')
    if args.out:
        tree = va.read_tree()
        same = {
            'sources_sha256_of_sums': va.sums_digest(va.package_of(tree)),
            'lean_mutants_sha256': va.sha256(tree['lean_mutants.json']),
            'checks_output_sha256': va.sha256(tree['expected_output.json']),
            'theorems_audited': found.get('theorems_audited'),
            'axioms_sha256': found.get('axioms_sha256'),
            'twins_accepted': found.get('twins_accepted'),
            'changes_refused': found.get('changes_refused'),
            'verdict': 'PASS' if ok else 'FAIL',
        }
        digest = hashlib.sha256(json.dumps(same, sort_keys=True).encode()).hexdigest()
        args.out.write_text(
            json.dumps(
                {
                    'isa': platform.machine(),
                    'exit_code': 0 if ok else 1,
                    **same,
                    'digest': digest,
                    'lean_version': found.get('lean_version'),
                    'seconds': found.get('seconds'),
                    'total_s': round(time.monotonic() - t, 3),
                },
                indent=1,
            )
            + '\n',
            encoding='utf-8',
        )
    print(f'VERDICT: {"PASS" if ok else "FAIL"} ({time.monotonic() - t:.0f} s)')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
