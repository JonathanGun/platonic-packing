"""Review of #150: are cubindod, dodindod and icoinico expressible by radicals?  (python3 review/150/galois_q5.py CERT_REPO_DIR)

For these three, sqrt5 lies in K = Q(s0), so s0 has degree m = deg P / 2 over F = Q(sqrt5), with minimal polynomial g.
g mod a prime of F above a split prime p is gcd(P mod p, r5(x) - sqrt5 mod p), where sqrt5 = r5(s0) in K (checked here
exactly: r5^2 = 5 mod P), or, for icoinico, the factor A + sqrt5 B of P over F (checked: (A + sqrt5 B)(A - sqrt5 B) = c P).
A factorisation pattern of g with a prime part l, m/2 < l <= m - 3, the other parts prime to l, gives an l-cycle in
Gal(g/F); a transitive group with such a cycle is primitive, so by Jordan's theorem it contains A_m, which is not solvable.
Then s0 is not expressible by radicals over F, nor over Q.  Only data of the submission is read; its code is not used."""
import sys, json, ast, collections, os
sys.path.insert(0, 'review/150'); CERT = sys.argv[1]; sys.argv = ['x', CERT]
import independent as I
import flint, sympy as sp
C = os.path.join(CERT, 'certificates')
def kelem(d):
    num = [int(v) for v in (ast.literal_eval(d['num_low_to_high']) if isinstance(d['num_low_to_high'], str) else d['num_low_to_high'])]
    return flint.fmpq_poly(num) / int(d['den'])
out = {}
NAMES = ('cubindod', 'dodindod', 'icoinico')
for name in NAMES:
    f = flint.fmpz_poly(I.coeffs_of(name)); n = f.degree(); fq = flint.fmpq_poly(I.coeffs_of(name))
    if name == 'icoinico':
        fac = json.load(open(os.path.join(C, 'f6_icoinico_sqrt5.json')))['factors']
        if isinstance(fac, str): fac = ast.literal_eval(fac)
        A = [int(v) for v in fac[0]['A']]; B = [int(v) for v in fac[0]['B']]; Ad, Bd = int(fac[0]['Ad']), int(fac[0]['Bd'])
        Aq, Bq = flint.fmpq_poly(A) / Ad, flint.fmpq_poly(B) / Bd
        norm = Aq * Aq - 5 * Bq * Bq
        q, r = divmod(norm, fq)
        ok = r == 0 and q.degree() == 0
        def gp(p, rt):
            if Ad % p == 0 or Bd % p == 0: return flint.nmod_poly([0], p)
            return (flint.nmod_poly([a % p for a in A], p) * pow(Ad % p, -1, p) + flint.nmod_poly([b % p for b in B], p) * (rt * pow(Bd % p, -1, p) % p))
        info = f'(A + sqrt5 B)(A - sqrt5 B) = {q} * f exactly: {ok}'
    else:
        d = json.load(open(os.path.join(C, f'f6_{name}_field.json')))['elems']['r5']
        r5 = kelem(d if 'num_low_to_high' in d else d['u'])
        if 'v' in d: assert d['v']['num_low_to_high'] in ('[]', []), 'r5 has a y part'
        rem = (r5 * r5 - 5) % fq
        ok = rem == 0
        den = int(r5.denom())
        rnum = [int(c) for c in (r5 * den).coeffs()]
        def gp(p, rt):
            fp = flint.nmod_poly([c % p for c in I.coeffs_of(name)], p)
            rp = flint.nmod_poly([c % p for c in rnum], p) * pow(den % p, -1, p)
            return fp.gcd(rp - rt)
        info = f'sqrt5 = r5(s0) with r5^2 - 5 = 0 mod f exactly: {ok}'
    m = n // 2
    cnt = collections.Counter(); first = {}
    for p in sp.primerange(7, 10**6):
        if p % 5 not in (1, 4): continue
        if I.coeffs_of(name)[-1] % p == 0: continue
        fp = flint.nmod_poly([c % p for c in I.coeffs_of(name)], p)
        if any(e > 1 for _, e in fp.factor()[1]): continue
        try: rt = int(sp.sqrt_mod(5, p))
        except Exception: continue
        g = gp(p, rt)
        if g.degree() != m: continue
        k = tuple(sorted((h.degree() for h, e in g.factor()[1]), reverse=True))
        cnt[k] += 1; first.setdefault(k, p)
        if sum(cnt.values()) >= 300: break
    jordan = []
    for k, p in first.items():
        for l in set(k):
            if sp.isprime(l) and m / 2 < l <= m - 3 and k.count(l) == 1 and all(math_gcd == 1 for math_gcd in [sp.gcd(l, x) for x in k if x != l]):
                jordan.append((l, '+'.join(map(str, k)), p))
    full = (m,) in first
    concl = (f'Gal(g/Q(sqrt5)) contains A{m} (g irreducible of degree {m}; a {jordan[0][0]}-cycle from the pattern {jordan[0][1]} mod a prime above {jordan[0][2]}; Jordan), '
             f'so s0 is not expressible by radicals') if jordan else 'not decided'
    out[name] = {'check': info, 'degree_over_Q(sqrt5)': m, 'patterns': {'+'.join(map(str, k)): v for k, v in cnt.most_common(12)}, 'conclusion': concl}
    print(name, json.dumps(out[name], indent=1), flush=True)
json.dump(out, open(os.path.join('review/150', 'galois_q5.json'), 'w'), indent=1)
