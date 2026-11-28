"""Review of #150: the value of dodintet in square roots.  (python3 review/150/dodintet_radicals.py)

P_w (Section 2.2 of the paper; w0 = sqrt2 * s0) has a Galois group of order 16 (a 2-group: factorisation patterns mod p
are 4+4, 2+2+2+2, 2+2+1+1+1+1, 1^8 with frequencies 1/2, 5/16, 1/8, 1/16).  Over F = Q(sqrt5) it splits into two
quartics, and the resolvent cubic of the quartic of w0 has three roots u1, u2, u3 in F, so w0 = -a3/4 + (sqrt u1 -
sqrt u2 - sqrt u3)/2 (Euler).  With u_i = t_i^2 c_i (t_i, c_i in F, c_i small) this gives the expression below.
Checked here: its minimal polynomial over Q is the degree-16 polynomial s0_minpoly of the certificate
(d45_dodintet_step0.json), and its value lies in the isolating interval [8.4777, 8.4778] of Table 2, so it is s0."""
import sympy as sp
r5 = sp.sqrt(5)
c1, c2, c3 = 3 * (13 + r5) / 2, (35 + 9 * r5) / 2, (15 + 3 * r5) / 2          # c2 = c1 c3 / 9
t1 = (48351675 + 21592475 * r5) / 17922116
t2 = sp.Rational(20942793, 17922116) + sp.Rational(54619007, 89610580) * r5
t3 = sp.Rational(3949581, 17922116) - sp.Rational(1345863, 89610580) * r5
a = sp.Rational(55247105, 8961058) + sp.Rational(11907671, 4480529) * r5
S0 = sp.sqrt(2) / 4 * (a + t1 * sp.sqrt(c1) - t2 * sp.sqrt(c2) - t3 * sp.sqrt(c3))
P = [718173877056862801, 0, -222091788070894190030, 0, 19536539391687659435660, 0, -392458968149684910584400, 0,
     2848035453131643393585200, 0, -6794875562406821364792000, 0, 191513684513999723504000, 0, -1587749942740395200000, 0,
     3212022419174560000]          # s0_minpoly of d45_dodintet_step0.json, constant term first
if __name__ == '__main__':
    z = sp.Symbol('z')
    mp_ = sp.Poly(sp.minimal_polynomial(S0, z), z)
    v = sp.N(S0, 60)
    print('s0 =', S0)
    print('value', v)
    print('minimal polynomial = s0_minpoly of the certificate:', mp_.monic() == sp.Poly(list(reversed(P)), z).monic())
    print('in [8.4777, 8.4778]:', sp.Rational('8.4777') < v < sp.Rational('8.4778'))
    print('c2 = c1 c3 / 9:', sp.simplify(c2 - c1 * c3 / 9) == 0)
