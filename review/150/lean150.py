"""Independent Lean build of the proofs submitted in #150 (packing-optimality-certificates v1.0.0, commit 57aa64bd).

The project has about 3,950 modules in the import closure of PackLean.Formal.N2All; the `decide +kernel` certificate
checks take about 410 CPU hours. This script compiles modules directly with the pinned `lean` binary (no Lake build
graph), so that the heavy modules can be spread over many machines and the results assembled:

  python3 lean150.py plan   LEAN_DIR OUT.json [BUILT.txt]   # import graph, heavy modules, shards (skips BUILT)
  python3 lean150.py build  LEAN_DIR PLAN.json SHARD|assemble [--procs P] [--deadline SECONDS]

`build` compiles the import closure of the shard's modules (or, for `assemble`, of the whole project plus the review's
own check file) in dependency order, skipping modules whose .olean is already present (downloaded from the shards of
this review), with P processes at a time. Each module is compiled as `lean -R LEAN_DIR -o X.olean -i X.ilean X.lean`
with LEAN_PATH set to the project's build directory and, where Mathlib is imported, the package build directories.
It writes build_log.jsonl (module, status, wall seconds, peak memory) and built.txt, and exits 1 if anything failed.

No step trusts the submission: the modules are compiled from the sources at the reviewed commit (whose SHA-256 sums
the workflow checks first), and the kernel checks every proof while compiling. The assembly prints the axioms of the
nineteen main theorems and of n2_all, and checks that n2_all has exactly the type of the claims in Formal/Spec.lean.
"""
import json, os, re, subprocess, sys, time, heapq

# CPU hours per case on the authors' machine (manuscript Table 8); cases without a figure get a small default.
CASE_HOURS = {'D44.Dodindod': 140, 'D44.Cubindod': 83, 'D44.Icoinico': 40, 'D44.Octinoct': 7, 'D28.Cub': 22, 'D40': 19,
              'D16.OctDod': 16, 'D30X.Oct': 15, 'D16.DodIco': 10, 'D30X.Cub': 9, 'D30': 8, 'D31': 7, 'D28.Ico': 6,
              'D16.IcoCub': 0.8, 'D16.IcoOct': 0.8, 'D16.IcoDod': 0.8, 'D16.CubOct': 0.5, 'D30S3': 3, 'DODINTET': 24}
CAP_HOURS = 6.5          # authors' CPU hours per shard (about 4.5 h on a 4-vCPU runner at 3 processes)
CHECK = 'PackLean.Review150.Check'
# the nineteen main theorems (Formal/N2All.lean): case -> (module, theorem)
CASES = {'cubinoct': ('PackLean.Formal.CubinoctUpper', 'PackLean.Formal.Up.cubinoct_n02_proof')}
for _c, _x in [('icoincub', 'IcoCub'), ('dodinico', 'DodIco'), ('icoinoct', 'IcoOct'), ('icoindod', 'IcoDod'), ('octindod', 'OctDod'),
               ('cubinico', 'CubIco'), ('icointet', 'IcoTet'), ('cubintet', 'CubTet'), ('octintet', 'OctTet'), ('octinico', 'OctIco'),
               ('dodincub', 'DodCub'), ('dodinoct', 'DodOct'), ('tetintet', 'TetTet'), ('dodintet', 'DodTet'), ('cubindod', 'CubDodR'),
               ('icoinico', 'IcoIco'), ('dodindod', 'DodDod'), ('octinoct', 'OctOct')]:
    CASES[_c] = (f'PackLean.Formal.Cases.{_x}', f'PackLean.Formal.Cases.{_x}.{_c}_n02_proof')


def checkfile(lean_dir, case):
    """the review's own check: the main theorem has exactly the type of the claim in Formal/Spec.lean; its axioms"""
    mod, thm = CASES[case]
    d = os.path.join(lean_dir, 'PackLean', 'Review150'); os.makedirs(d, exist_ok=True)
    open(os.path.join(d, case + '.lean'), 'w').write(
        f"import PackLean.Formal.Spec\nimport {mod}\n\n"
        f"/-- Review of #150: the main theorem has exactly the type of the claim `{case}_n02` of Formal/Spec.lean. -/\n"
        f"theorem review150_{case} : PackLean.Formal.{case}_n02 := {thm}\n\n"
        f"#print axioms review150_{case}\n#print axioms {thm}\n")
    return f'PackLean.Review150.{case}', [ 'PackLean.Formal.Spec', mod]


def strip(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i): depth += 1; i += 2; continue
        if depth and text.startswith('-/', i): depth -= 1; i += 2; continue
        if not depth: out.append(text[i])
        i += 1
    return re.sub(r'--[^\n]*', '', ''.join(out))


def scan(lean_dir):
    mods = {}
    for dp, dn, fn in os.walk(os.path.join(lean_dir, 'PackLean')):
        for f in fn:
            if not f.endswith('.lean'): continue
            p = os.path.join(dp, f); rel = os.path.relpath(p, lean_dir)
            m = rel[:-5].replace(os.sep, '.')
            body = strip(open(p, encoding='utf-8').read())
            imps = []
            for line in body.splitlines():
                s = line.strip()
                if not s: continue
                if s.startswith('import '): imps += s.split()[1:]; continue
                break
            mods[m] = {'path': rel, 'imps': imps, 'bytes': os.path.getsize(p), 'heavy': 'decide +kernel' in body}
    return mods


def closure(mods, roots):
    seen, st = set(), list(roots)
    while st:
        m = st.pop()
        if m in seen or m not in mods: continue
        seen.add(m); st += [i for i in mods[m]['imps'] if i.startswith('PackLean')]
    return seen


def case_of(m):
    parts = m.split('.')
    if parts[1] in ('E3i', 'D45DT'): return 'DODINTET'
    for k in sorted(CASE_HOURS, key=len, reverse=True):
        if m.startswith('PackLean.' + k + '.') or m == 'PackLean.' + k: return k
    return None


def mathlib_closure(mods, need):
    """modules that import Mathlib, directly or through PackLean modules"""
    ml = {}
    def f(m):
        if m in ml: return ml[m]
        ml[m] = False
        r = any(i.startswith(('Mathlib', 'Batteries', 'Aesop', 'Qq', 'Plausible')) for i in mods[m]['imps']) or \
            any(f(i) for i in mods[m]['imps'] if i in mods)
        ml[m] = r; return r
    return {m for m in need if f(m)}


def plan(lean_dir, out, built_file=None):
    mods = scan(lean_dir)
    need = closure(mods, ['PackLean.Formal.N2All'])
    missing = sorted(i for m in need for i in mods[m]['imps'] if i.startswith('PackLean') and i not in mods)
    built = set(open(built_file).read().split()) if built_file and os.path.exists(built_file) else set()
    ml = mathlib_closure(mods, need)
    heavy = sorted(m for m in need if mods[m]['heavy'] and m not in ml and m not in built)
    # cost: the case's hours shared by the bytes of its heavy modules
    tot = {}
    for m in heavy: c = case_of(m); tot[c] = tot.get(c, 0) + mods[m]['bytes']
    cost = {m: (CASE_HOURS.get(case_of(m), 1.0) * mods[m]['bytes'] / tot[case_of(m)]) for m in heavy}
    # this wave: heavy modules whose heavy dependencies are all built already (earlier waves)
    hs = set(m for m in need if mods[m]['heavy'] and m not in ml)
    ready = [m for m in heavy if not ((closure(mods, mods[m]['imps']) & hs) - built)]
    items = sorted(([m] for m in ready), key=lambda g: -cost[g[0]])
    pools = {}
    for g in items:
        big = any(m.startswith('PackLean.D44.') for m in g)
        pools.setdefault(big, []).append(g)
    shards = []
    for big, gs in pools.items():
        cap = CAP_HOURS * (0.8 if big else 1.0)
        heap = []
        for g in gs:
            c = sum(cost[m] for m in g)
            if heap and heap[0][0] + c <= cap:
                load, i = heapq.heappop(heap); shards[i]['mods'] += g; shards[i]['hours'] += c
                heapq.heappush(heap, (load + c, i))
            else:
                shards.append({'mods': list(g), 'hours': c, 'procs': 2 if big else 3})
                heapq.heappush(heap, (c, len(shards) - 1))
    for i, s in enumerate(shards): s['id'] = i; s['hours'] = round(s['hours'], 2)
    res = {'modules': {m: mods[m] for m in need}, 'mathlib': sorted(ml), 'missing': missing, 'shards': shards,
           'heavy_left': len(heavy), 'wave_modules': len(ready), 'hours_left': round(sum(cost.values()), 1),
           'hours_wave': round(sum(cost[m] for m in ready), 1), 'built_before': len(built)}
    json.dump(res, open(out, 'w'))
    print(json.dumps({'modules': len(need), 'mathlib': len(ml), 'missing': missing[:5], 'heavy_left': len(heavy),
                      'wave_modules': len(ready), 'shards': len(shards), 'hours_wave': res['hours_wave'],
                      'largest_shard_h': max((s['hours'] for s in shards), default=0)}))


def lean_bin():
    for c in [os.environ.get('LEAN_BIN'), os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'),
              '/opt/lean436/bin/lean']:
        if c and os.path.exists(c): return c
    return 'lean'


def build(lean_dir, plan_file, which, procs=3, deadline=None):
    P = json.load(open(plan_file)); mods = P['modules']
    if which.startswith('case:'):
        cm, imps = checkfile(lean_dir, which[5:])
        mods[cm] = {'path': f'PackLean/Review150/{which[5:]}.lean', 'imps': imps, 'bytes': 0, 'heavy': False}
        roots = [cm]
    elif which == 'assemble':
        roots = list(mods) + ([CHECK] if os.path.exists(os.path.join(lean_dir, 'PackLean', 'Review150', 'Check.lean')) else [])
        if CHECK in roots:
            mods[CHECK] = {'path': 'PackLean/Review150/Check.lean', 'imps': ['PackLean.Formal.N2All', 'PackLean.Formal.Spec'],
                           'bytes': 0, 'heavy': False}
    else:
        sh = P['shards'][int(which)]; roots = sh['mods']; procs = sh.get('procs', procs)
    todo = closure(mods, roots)
    libdir = os.path.join(lean_dir, '.lake', 'build', 'lib', 'lean')
    pk = os.path.join(lean_dir, '.lake', 'packages')
    paths = [libdir] + ([os.path.join(pk, d, '.lake', 'build', 'lib', 'lean') for d in sorted(os.listdir(pk))] if os.path.isdir(pk) else [])
    env = dict(os.environ, LEAN_PATH=':'.join(paths))
    olean = lambda m: os.path.join(libdir, *m.split('.')) + '.olean'
    present = {m for m in todo if os.path.exists(olean(m))}   # compiled elsewhere (earlier waves); usable once its imports are
    deps = {m: {i for i in mods[m]['imps'] if i in todo} for m in todo}
    done = set()
    def promote():
        ch = True
        while ch:
            ch = False
            for m in present - done:
                if deps[m] <= done: done.add(m); ch = True
    log = open('build_log.jsonl', 'a'); failed = set(); running = {}
    t_end = time.time() + deadline if deadline else None
    prio = lambda m: -mods[m]['bytes'] * (50 if mods[m]['heavy'] else 1)
    lean = lean_bin(); print('lean:', lean, '| modules to build:', len(todo - present), 'of', len(todo), flush=True)
    while True:
        promote()
        ready = sorted((m for m in todo - done - present - failed - set(running.values())
                        if deps[m] <= done), key=prio)
        blocked = [m for m in todo - done - present - failed - set(running.values()) if deps[m] & failed]
        for m in blocked: failed.add(m); log.write(json.dumps({'module': m, 'status': 'skipped (a dependency failed)'}) + '\n')
        while ready and len(running) < procs and not (t_end and time.time() > t_end):
            m = ready.pop(0); o = olean(m); os.makedirs(os.path.dirname(o), exist_ok=True)
            err = open(o[:-6] + '.out', 'w')
            p = subprocess.Popen([lean, '-R', lean_dir, '-o', o + '.tmp', '-i', o[:-6] + '.ilean', os.path.join(lean_dir, mods[m]['path'])],
                                 env=env, stdout=err, stderr=subprocess.STDOUT, cwd=lean_dir)
            p._t0 = time.time(); p._m = m; running[p.pid] = m; running_procs[p.pid] = p
        if not running:
            break
        pid, status, ru = os.wait4(-1, 0)
        p = running_procs.pop(pid); m = running.pop(pid); o = olean(m)
        ok = os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0 and os.path.exists(o + '.tmp')
        if ok: os.replace(o + '.tmp', o); done.add(m)
        else: failed.add(m)
        import hashlib
        rec = {'module': m, 'sha256': hashlib.sha256(open(o, 'rb').read()).hexdigest() if ok else None, 'status': 'ok' if ok else f'FAILED (exit {os.WEXITSTATUS(status) if os.WIFEXITED(status) else "signal %d" % os.WTERMSIG(status)})',
               'seconds': round(time.time() - p._t0, 1), 'max_rss_mb': round(ru.ru_maxrss / 1024), 'heavy': mods[m]['heavy']}
        log.write(json.dumps(rec) + '\n'); log.flush()
        print(rec, flush=True)
    promote(); left = todo - done - failed
    open('built.txt', 'w').write('\n'.join(sorted(done)) + '\n')
    print(json.dumps({'built_or_present': len(done), 'failed': len(failed), 'not_started': len(left)}), flush=True)
    return 0 if not failed and not left else 1


def blocks(text):
    """a certificate module as (header, [theorem block], tail): each block is the `set_option ... in` lines just above a
    one-line theorem proved `by decide +kernel`, and the theorem; the tail is everything after the last block (e.g. the
    theorem that chains the segments, and `end`). Returns None if anything else stands between two blocks."""
    lines = text.split('\n')
    th = [i for i, l in enumerate(lines) if l.startswith('theorem ') and l.rstrip().endswith(':= by decide +kernel')]
    if not th: return None
    starts = []
    for i in th:
        s = i
        while s > 0 and lines[s - 1].startswith('set_option ') and lines[s - 1].rstrip().endswith(' in'): s -= 1
        starts.append(s)
    for a, b in zip(th, starts[1:]):
        if any(l.strip() for l in lines[a + 1:b]): return None
    return '\n'.join(lines[:starts[0]]), [lines[s:i + 1] for s, i in zip(starts, th)], '\n'.join(lines[th[-1] + 1:])


def probe(lean_dir, mod, ks):
    """build files made of the first k theorems of `mod` (each alone, one process), to measure time and memory"""
    plan(lean_dir, 'probe_plan.json')
    P = json.load(open('probe_plan.json')); mods = P['modules']
    src = open(os.path.join(lean_dir, mods[mod]['path'])).read()
    header, bl, tail = blocks(src)
    ns = [l for l in header.split('\n') if l.startswith('namespace ')]
    names = []
    for k in ks:
        name = f'PackLean.Review150.Probe{k}'
        body = header + '\n' + '\n'.join('\n'.join(b) for b in bl[:k]) + '\n' + ('end ' + ns[0][10:] + '\n' if ns else '')
        path = f'PackLean/Review150/Probe{k}.lean'
        os.makedirs(os.path.join(lean_dir, 'PackLean', 'Review150'), exist_ok=True)
        open(os.path.join(lean_dir, path), 'w').write(body)
        mods[name] = {'path': path, 'imps': mods[mod]['imps'], 'bytes': len(body), 'heavy': True}
        names.append(name)
    print('module', mod, 'theorems', len(bl))
    P['shards'] = [{'id': 0, 'mods': names, 'procs': 1, 'hours': 0}]
    json.dump(P, open('probe_plan.json', 'w'))
    return build(lean_dir, 'probe_plan.json', '0', 1)


running_procs = {}

if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'plan': plan(a[1], a[2], a[3] if len(a) > 3 else None)
    elif a[0] == 'probe': sys.exit(probe(os.path.abspath(a[1]), a[2], [int(x) for x in a[3:]]))
    elif a[0] == 'build':
        procs = int(a[a.index('--procs') + 1]) if '--procs' in a else 3
        dl = float(a[a.index('--deadline') + 1]) if '--deadline' in a else None
        sys.exit(build(os.path.abspath(a[1]), a[2], a[3], procs, dl))
