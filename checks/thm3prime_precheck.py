"""Exact precheck of every kernel comparison that S08/Res2.lean asks Lean to verify for Theorem 3' (per-residue constants).
For each residue class s = 0..12 (n >= 100): constants (R_s, E_s) of the exchange; the comparisons Ka, Kb1, Kb2 (b=14),
Kc0, Kc_a (b=12), and the case (d) table checks with u <= a (and v < 14-2a for the 12/13 family).
Prints PASS only if all hold (with equality exactly at the exchange)."""
from fractions import Fraction as Fr
from math import factorial
import sys
def cc(d): return Fr((d+1)*d**d, factorial(d))
def table(F, M):
    U=[Fr(1)]
    for m in range(1,M+1):
        best=Fr(0)
        for d in range(1,m+1):
            if d in F: continue
            v=cc(d)*U[m-d]
            if v>best: best=v
        U.append(best)
    return U
tab14=table({14},112); tab12=table({12},48); tab1213=table({12,13},155)
def RE(s):
    if s<=6: return cc(13)**14/cc(14)**13,182
    if s==7: return cc(14)**7/(cc(12)**6*cc(13)**2),98
    if s==8: return cc(14)**8/(cc(12)**5*cc(13)**4),112
    k=s-8  # s=9..12 -> a=13-s = 4..1
    a=13-s
    return cc(12)**a*cc(13)**(14-2*a-0)/cc(14)**(0) if False else None,0
def RE(s):
    if s<=6: return cc(13)**14/cc(14)**13,182
    if s==7: return cc(14)**7/(cc(12)**6*cc(13)**2),98
    if s==8: return cc(14)**8/(cc(12)**5*cc(13)**4),112
    a=13-s; v0=14-2*a; t=s-8   # s=9: a=4,v0=6,t=9 fourteens; D=12a+13v0
    return cc(12)**a*cc(13)**v0/cc(14)**(s) , 12*a+13*v0
ok=True
for s in range(13):
    R,E=RE(s)
    if s<=8:
        a=s
        c=[R**182*cc(14)**(13*E)<=cc(13)**(14*E)]
        if a>=1:
            c+= [R**168*cc(12)**(14*E)<=cc(14)**(12*E), R**156*cc(12)**(13*E)<=cc(13)**(12*E)]
            c+= [R**(14*u)*tab14[14*u]**E<=(cc(14)**u)**E for u in range(1,a+1)]
    else:
        a=13-s
        c=[R**182*cc(14)**(13*E)<=cc(13)**(14*E), cc(12)**(14*E)<=R**168*cc(14)**(12*E),
           (R**168*cc(14)**(12*E))**a*(R**182*cc(14)**(13*E))**(14-2*a)<=(cc(12)**(14*E))**a*(cc(13)**(14*E))**(14-2*a)]
        c+= [R**(12*u)*tab12[12*u]**E<=(cc(12)**u)**E for u in range(1,a+1)]
        c+= [R**(12*u+13*v)*tab1213[12*u+13*v]**E<=(cc(12)**u*cc(13)**v)**E for u in range(1,a+1) for v in range(1,14) if v+2*a<14]
    print(s,'E=',E,'all ok' if all(c) else 'FAIL '+str([i for i,x in enumerate(c) if not x]), len(c),'checks')
    ok&=all(c)
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
