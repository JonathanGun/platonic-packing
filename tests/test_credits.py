"""Every refinement names the person who refined the packing AND everyone it came from (Alejandro's rule, 28 Nov 2026)."""
import glob, json, os, sys, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import credits as C


def records():
    out = {}
    for f in glob.glob(os.path.join(ROOT, 'records', '*', '*_n[0-9][0-9].json')) + glob.glob(os.path.join(ROOT, 'records', '*', '*_n100.json')):
        if any(x in f for x in ('/symmetric/', '/community/', '/external/')): continue
        r = json.load(open(f, encoding='utf-8')); out[r['record_id']] = r
    return out


class Credits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.recs = records()

    def test_balanced(self):
        bad = [rid for rid, r in self.recs.items() if (r.get('found_by') or '').count('(') != (r.get('found_by') or '').count(')')]
        self.assertEqual(bad, [])

    def test_refinements_name_the_origin(self):
        bad = []
        for rid, r in self.recs.items():
            s = r.get('search') or {}; fb = r.get('found_by') or ''
            if s.get('move') == 'community' and not r.get('derived_from') and s.get('record_file'):
                f = os.path.join(ROOT, s['record_file'])
                if not os.path.exists(f): continue
                seed = C.repair(json.load(open(f, encoding='utf-8')).get('found_by') or '')
                missing = [n for n in C.names_in(seed) if n.strip() and n.strip() not in fb]
                if missing: bad.append((rid, missing))
        self.assertEqual(bad[:10], [])

    def test_cut_packings_keep_the_larger_packings_credit(self):
        bad = []
        for rid, r in self.recs.items():
            p, n = rid.rsplit('_n', 1); up = self.recs.get(f'{p}_n{int(n) + 1:02d}')
            if r.get('derived_from') and up:
                missing = [x for x in C.names_in(up.get('found_by') or '') if x.strip() and x.strip() not in (r.get('found_by') or '')]
                if missing: bad.append((rid, missing))
        self.assertEqual(bad[:10], [])

    def test_the_searchs_refiner_is_named(self):
        self.assertEqual([rid for rid, r in self.recs.items() if 're-tightened by the search)' in (r.get('found_by') or '')], [])


if __name__ == '__main__':
    unittest.main()
