"""Independent exact checks for the fixed-dimension simplex product formula."""
from fractions import Fraction
from math import factorial


def factor(d):
    return Fraction((d+1)*d**d, factorial(d))


def balanced(n,k):
    d,r = divmod(n,k)
    return factor(d)**(k-r)*factor(d+1)**r


def verify(limit=210):
    values=[Fraction(1)]
    factors=[None]+[factor(d) for d in range(1,limit+1)]
    for n in range(1,limit+1):
        actual=max(factors[d]*values[n-d] for d in range(1,n+1))
        q,s=divmod(n,13)
        candidates={max(1,q),q+bool(s)}
        assert actual==max(balanced(n,k) for k in candidates)
        if n>=100:
            k=q if s<=8 else q+1
            assert actual==balanced(n,k)
        values.append(actual)
    for s in range(1,13):
        low=factor(14)**s/factor(13)**s
        high=factor(12)**(13-s)*factor(13)**(s-12)
        assert (low>high)==(s<=8) and low!=high
    print(f'All ordered partitions checked by exact recurrence through n={limit}; all 12 residue comparisons checked.')


if __name__=='__main__':
    verify()
