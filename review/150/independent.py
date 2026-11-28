"""Independent checks for the review of #150, written for the review (no code of the submission is imported or run).

  python3 review/150/independent.py CERT_REPO_DIR

It reads only data: the coefficient lists of the six polynomials (certificates/*.json of the submission), and the
catalogue's own records. It checks, with python-flint (exact integer factorisation, rigorous root isolation) and
sympy (exact Sturm counts):
  1. each polynomial P of Table 2 is irreducible over Q, has exactly one real root in the stated interval, and that
     root has the stated rank among the real roots and the printed decimal expansion;
  2. the polynomials printed in the paper (tetintet's quintic, P_u, P_w) agree with the coefficient files;
  3. the two ends of every enclosure of Formal/Spec.lean contain s0, and b - a < 6e-10;
  4. no record of the catalogue for two pieces is below the proved minimum (that would contradict the theorem), and
     how close each record is to it.
"""
import json, math, os, sys
from fractions import Fraction as Fr

import flint
import sympy as sp
import mpmath as mp

mp.mp.dps = 120
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CERT = sys.argv[1] if len(sys.argv) > 1 else '.'
X = sp.Symbol('x')


def parse_poly(text, var):
    """integer coefficients (constant first) of a polynomial written as 'a*z**k + b*z - c' (parsed by hand, not
    evaluated, since the text is data of the submission)"""
    import re
    s = text.replace(' ', '')
    if not re.fullmatch(rf'[0-9*+\-{var}]+', s): raise ValueError('unexpected characters in ' + s[:80])
    out = {}
    for sign, coef, has_v, power in re.findall(rf'([+-]?)(\d*)\*?({var}?)(?:\*\*(\d+))?', s):
        if not coef and not has_v: continue
        k = (int(power) if power else 1) if has_v else 0
        out[k] = out.get(k, 0) + (-1 if sign == '-' else 1) * (int(coef) if coef else 1)
    return [out.get(k, 0) for k in range(max(out) + 1)]


def coeffs_of(name):
    c = os.path.join(CERT, 'certificates')
    if name == 'tetintet':
        return [19, 231, -1296, 2528, -2112, 576]          # printed in Table 2: 576s^5 - 2112s^4 + 2528s^3 - 1296s^2 + 231s + 19
    if name == 'dodintet':
        return parse_poly(json.load(open(os.path.join(c, 'd45_dodintet_step0.json')))['0a']['s0_minpoly'], 'z')
    if name == 'cubindod':
        return [int(v) for v in json.load(open(os.path.join(c, 'f6_cubindod_minpoly.json')))['coeffs_low_to_high']]
    return [int(v) for v in json.load(open(os.path.join(c, f'f6_{name}_poly.json')))['coeffs_low_to_high']]


# Table 2 and the decimal expansions of Section 2.2: (interval, rank of s0 among the real roots counted from the
# largest (1 = largest), number of real roots counted as in the table, expansion)
TABLE2 = {
    'tetintet': ('1.9535', '1.9536', 1, 3, '1.9535642445615807029'),
    'dodintet': ('8.4777', '8.4778', None, None, '8.4777897361038792480'),
    'cubindod': ('0.9155', '0.9156', 1, 4, '0.9155438531793994491'),
    'icoinico': ('1.9630', '1.9631', 2, 14, '1.9630860471342910364'),
    'dodindod': ('1.9875', '1.9876', 2, 6, '1.9875980855049947651'),
    'octinoct': ('1.9331', '1.9332', None, None, '1.9331195811606003609'),
}
PW = [-847451401, 11945402655, -18671720005, -192163705700, 32712177055, 458126541650, -21308599500, -2762355250, 112013225]
PU = [318096, -149058216, -141094111, -64286316, 40086230, -63585132, 66450657, -12741864, -2033408, 357888, 36864]
# Formal/Spec.lean, the enclosures EdgeBetween K C 2 a b
SPEC = {
    'tetintet': (lambda: (mp.mpf(1953564244) / 10**9, mp.mpf(19535642446) / 10**10)),
    'dodintet': (lambda: (2 * mp.sqrt(2) * mp.mpf(14986756529) / (5 * 10**9), 2 * mp.sqrt(2) * mp.mpf(14986756530) / (5 * 10**9))),
    'cubindod': (lambda: (mp.mpf(915543853) / 10**9, mp.mpf(9155438532) / 10**10)),
    'icoinico': (lambda: (mp.mpf(1963086047) / 10**9, mp.mpf(19630860472) / 10**10)),
    'dodindod': (lambda: (mp.mpf(9937990427) / (5 * 10**9), mp.mpf(19875980856) / 10**10)),
    'octinoct': (lambda: (mp.mpf(1933119581) / 10**9, mp.mpf(19331195812) / 10**10)),
}
s5, s2, s3, s6, s10 = (mp.sqrt(v) for v in (5, 2, 3, 6, 10))
# Formal/Spec.lean, the thirteen closed forms IsMinEdge K C 2 s
CLOSED = {
    'cubinoct': 1 + s2, 'icoincub': 1 + 2 * s5 / 3, 'dodinico': 2 + 2 * s5 / 5, 'icoinoct': mp.sqrt(mp.mpf(9) / 2 + 2 * s5),
    'icoindod': s5 - 1, 'octindod': (2 * s5 + s10 - s2 - 4) / 3, 'cubinico': (49 * s5 - 53) / 38,
    'icointet': 2 * s2 * (1 + 2 / s5), 'cubintet': 2 + s6 / 2 + 2 * s3 / 3, 'octintet': mp.mpf(3), 'octinico': 3 * s2 - s10,
    'dodincub': (16 + 334 * s2 + 46 * s5 + 137 * s10) / 267, 'dodinoct': (411 * s2 + 157 * s10) / 228,
}


def real_roots(c):
    """rigorously isolated real roots (flint/arb), sorted"""
    f = flint.fmpz_poly(c)
    out = []
    for r in f.complex_roots():
        z = r[0] if isinstance(r, tuple) else r
        if z.imag == 0:
            out.append(z.real)
    return sorted(out, key=lambda b: float(b.mid()))


def check_poly(name):
    c = coeffs_of(name); f = flint.fmpz_poly(c)
    res = {'degree': f.degree()}
    content, fac = f.factor()
    res['irreducible'] = len(fac) == 1 and fac[0][1] == 1 and fac[0][0].degree() == f.degree()
    lo, hi, rank, nreal, digits = TABLE2[name]
    P = sp.Poly(list(reversed(c)), X)
    res['sturm_roots_in_interval'] = int(P.count_roots(sp.Rational(lo), sp.Rational(hi)))
    rr = real_roots(c)
    res['real_roots'] = len(rr)
    inside = [i for i, b in enumerate(rr) if float(b.mid()) >= float(lo) and float(b.mid()) <= float(hi)]
    if name in ('dodintet', 'octinoct'):
        pos = [b for b in rr if float(b.mid()) > 0]
        res['positive_real_roots'] = len(pos)
        res['rank_from_largest_among_positive'] = len(pos) - [i for i, b in enumerate(pos) if float(lo) <= float(b.mid()) <= float(hi)][0]
    else:
        res['rank_from_largest'] = len(rr) - inside[0] if inside else None
        res['rank_matches'] = res['rank_from_largest'] == rank and res['real_roots'] == nreal
    # the root to 100 digits, by bisection with exact rational arithmetic
    a, b = Fr(lo), Fr(hi)
    fa = sum(Fr(ci) * a**i for i, ci in enumerate(c))
    for _ in range(360):
        m = (a + b) / 2; fm = sum(Fr(ci) * m**i for i, ci in enumerate(c))
        if (fm > 0) == (fa > 0): a, fa = m, fm
        else: b = m
    root = mp.mpf(a.numerator) / a.denominator
    res['root'] = mp.nstr(root, 40)
    res['expansion_matches'] = mp.nstr(root, 21).startswith(digits[:20]) or abs(root - mp.mpf(digits)) < mp.mpf(10) ** -19
    A, B = SPEC[name]()
    res['spec_a_le_s0_le_b'] = bool(A <= root <= B)
    res['spec_b_minus_a'] = float(B - A)
    if name == 'tetintet':
        bad = [p for p in sp.primerange(3, 400) if (576 * 19) % p and sp.discriminant(P) % p]
        pats = {}
        for p in bad:
            fl = sp.Poly(P.as_expr(), X, modulus=p).factor_list()[1]
            pats.setdefault(tuple(sorted((g.degree() for g, e in fl for _ in range(e)), reverse=True)), p)
        res['mod_157'] = sorted((g.degree() for g, e in sp.Poly(P.as_expr(), X, modulus=157).factor_list()[1] for _ in range(e)), reverse=True)
        res['galois'] = 'S5 (irreducible of prime degree 5 with a transposition: pattern 2+1+1+1)' if (2, 1, 1, 1) in pats and res['irreducible'] else '?'
    if name == 'octinoct':
        u = sp.Symbol('u')
        Pu = sp.Poly(list(reversed(PU)), u)
        res['equals_Pu_of_s_squared'] = sp.Poly(Pu.as_expr().subs(u, X**2), X) == P or sp.Poly(Pu.as_expr().subs(u, X**2), X) == -P
        res['Pu_irreducible'] = len(flint.fmpz_poly(PU).factor()[1]) == 1
        res['Pu_galois'] = galois_mod_p(PU)
    if name == 'dodintet':
        w0 = mp.sqrt(2) * root
        pw = flint.fmpz_poly(PW)
        res['Pw_irreducible'] = len(pw.factor()[1]) == 1 and pw.factor()[1][0][1] == 1
        res['Pw_at_sqrt2_s0'] = mp.nstr(sum(mp.mpf(ci) * w0**i for i, ci in enumerate(PW)), 5)
        pr = real_roots(PW)
        res['Pw_real_roots'] = len(pr)
        res['w0'] = mp.nstr(w0, 20)
        res['w0_rank_from_largest'] = len(pr) - [i for i, bb in enumerate(pr) if abs(float(bb.mid()) - float(w0)) < 1e-9][0]
        res['w0_in_11.9894_11.9895'] = bool(mp.mpf('11.9894') <= w0 <= mp.mpf('11.9895'))
        wtext = json.load(open(os.path.join(CERT, 'certificates', 'd45_dodintet_step0.json')))['0a']['w_minpoly']
        res['Pw_as_printed_equals_file'] = parse_poly(wtext.split(':', 1)[1], 'z') == PW
        res['Pw_galois'] = galois_mod_p(PW)
        z = sp.Symbol('z')
        sw = sp.expand(sp.Poly(list(reversed(PW)), z).as_expr().subs(z, sp.sqrt(2) * X) * sp.Poly(list(reversed(PW)), z).as_expr().subs(z, -sp.sqrt(2) * X))
        res['P_is_Pw(sqrt2 s)Pw(-sqrt2 s)_up_to_a_constant'] = sp.Poly(sw, X).monic() == P.monic()
    return res, root


def galois_mod_p(c):
    """factorisation patterns mod p and what they imply (Jordan's theorem)"""
    P = sp.Poly(list(reversed(c)), X); n = P.degree(); disc = int(sp.discriminant(P)); lc = int(c[-1])
    pats = {}
    for p in sp.primerange(3, 600):
        if lc % p == 0 or disc % p == 0: continue
        pats.setdefault(tuple(sorted((g.degree() for g, e in sp.Poly(P.as_expr(), X, modulus=p).factor_list()[1] for _ in range(e)), reverse=True)), p)
    square = disc > 0 and sp.sqrt(disc).is_integer
    jordan = [k for k in pats if any(sp.isprime(x) and n / 2 < x <= n - 3 for x in k)]
    if (n,) in pats and jordan and not square:
        return f'S{n}: transitive ({n}-cycle mod {pats[(n,)]}), a prime cycle of length in (n/2, n-3] ({"+".join(map(str, jordan[0]))} mod {pats[jordan[0]]}), discriminant not a square'
    return 'not decided: ' + ', '.join('+'.join(map(str, k)) for k in pats)


def record(pid):
    f = os.path.join(ROOT, 'records', pid, f'{pid}_n02.json')
    return json.load(open(f, encoding='utf-8')) if os.path.exists(f) else None


def main():
    out = {'polynomials': {}, 'catalogue': {}}
    s0 = {}
    for name in TABLE2:
        r, root = check_poly(name); s0[name] = root; out['polynomials'][name] = r
        print(name, json.dumps(r, default=str), flush=True)
    vals = dict(CLOSED); vals.update(s0)
    for pid, v in vals.items():
        rec = record(pid)
        if not rec:
            out['catalogue'][pid] = 'no record'; continue
        st = rec.get('s_tight') or rec['s_full']
        out['catalogue'][pid] = {'proved': mp.nstr(v, 15), 's_tight': st, 's_full': rec['s_full'],
                                 'not_below': bool(mp.mpf(st) >= v * (1 - mp.mpf(10) ** -12)), 'rel_above': float((mp.mpf(st) - v) / v),
                                 'closed_form_conjecture': rec.get('closed_form_conjecture')}
        print(pid, json.dumps(out['catalogue'][pid], default=str), flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'independent_results.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
