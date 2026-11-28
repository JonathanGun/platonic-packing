"""Preparation for the independent check of #150 (run on a GitHub runner, see .github/workflows/review150-prepare.yml).

  python3 prepare150.py e3i   LEAN_DIR EXTRACTED_DIR   # put the release's generated dodintet modules in place,
                                                     # each checked against the SHA-256 lists stored in git
  python3 prepare150.py audit LEAN_DIR                 # commands that run code while Lean compiles a file

The audit fails on any such command outside the four hand-written files reviewed by hand (AxiomAudit.lean and three
files that define notation or a small elaborator)."""
import hashlib, json, os, re, shutil, sys

REVIEWED = {'PackLean/AxiomAudit.lean', 'PackLean/Formal/PolytopeSolids.lean', 'PackLean/Formal/CubinoctFar.lean',
            'PackLean/Formal/CubinoctLocal.lean'}
META = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(#eval|#exit|run_cmd|run_elab|run_meta|run_tac|initialize|builtin_initialize|'
                  r'elab\b|elab_rules|macro\b|macro_rules|syntax\b|declare_syntax_cat|unsafe\b|@\[extern|@\[implemented_by|'
                  r'@\[export|@\[init|#load|set_option\s+(?:debug|trace\.compiler|compiler)|open\s+.*IO)', re.M)


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def e3i(lean_dir, extracted):
    want = {}
    for line in open(os.path.join(lean_dir, 'tools', 'e3i', 'sha256_bun_nt.txt'), encoding='utf-8'):
        if line.startswith('#') or not line.strip(): continue
        h, p = line.split(None, 1); want[p.strip().lstrip('*').replace('\\', '/')] = h
    meta = json.load(open(os.path.join(lean_dir, 'tools', 'e3i', 'export_meta_kernel.json'), encoding='utf-8'))
    for f in meta['files']: want[f['path'].replace('\\', '/')] = f['sha256']
    found = {}
    for dp, dn, fn in os.walk(extracted):
        for f in fn:
            full = os.path.join(dp, f); rel = full.replace('\\', '/')
            i = rel.find('PackLean/E3i/')
            if i >= 0: found[rel[i:]] = full
    bad, missing, extra = [], [], []
    for p, h in want.items():
        if p not in found: missing.append(p); continue
        if sha(found[p]) != h: bad.append(p)
    for p in found:
        if p not in want and p.endswith('.lean'): extra.append(p)
    print(json.dumps({'listed': len(want), 'found': len(found), 'mismatch': bad[:5], 'missing': missing[:5], 'unlisted_lean': extra[:5],
                      'n_mismatch': len(bad), 'n_missing': len(missing), 'n_unlisted': len(extra)}))
    ok_missing = [p for p in missing if p.endswith(('Bun/All.lean', 'Bun/NTree.lean'))]   # written but not built (README)
    if bad or extra or len(missing) > len(ok_missing): sys.exit('generated dodintet modules do not match the stored SHA-256 lists')
    for p, full in found.items():
        if p in want:
            dst = os.path.join(lean_dir, p); os.makedirs(os.path.dirname(dst), exist_ok=True); shutil.copy2(full, dst)
    print('placed', sum(1 for p in found if p in want), 'files')


def audit(lean_dir):
    hits = []
    for dp, dn, fn in os.walk(os.path.join(lean_dir, 'PackLean')):
        for f in fn:
            if not f.endswith('.lean'): continue
            full = os.path.join(dp, f); rel = os.path.relpath(full, lean_dir).replace(os.sep, '/')
            text = open(full, encoding='utf-8').read()
            for m in META.finditer(text):
                hits.append((rel, text.count('\n', 0, m.start()) + 1, m.group(1)))
    outside = [h for h in hits if h[0] not in REVIEWED and '/Test/' not in h[0]]
    print(json.dumps({'hits': len(hits), 'in_reviewed_files': sorted({h[0] for h in hits if h[0] in REVIEWED}),
                      'outside': outside[:20], 'n_outside': len(outside)}, ensure_ascii=False))
    if outside: sys.exit('compile-time code outside the reviewed files')


if __name__ == '__main__':
    if sys.argv[1] == 'e3i': e3i(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == 'audit': audit(sys.argv[2])
