"""Exact midpoint and conditional swap checks. No external dependencies."""
from fractions import Fraction as F
from itertools import permutations,combinations_with_replacement


def swap_check():
    transitions=0
    for n in range(2,9):
        for j in range(1,n+1):
            for l in range(1,n+1):
                if l==j:
                    continue
                for cutoff in range(n+1):
                    change=int(l<=cutoff)-int(j<=cutoff)
                    w=int(l<j)-change
                    assert w in (0,1)
                    for rank in range(1,n+1):
                        for k in range(n+1):
                            z=rank-1+int(l<j)-(k+change)
                            actual=int(z<0)+int(z<=0)-2*int(rank<=k)
                            formula=int(w==0 and rank==k+1)-int(w==1 and rank==k)
                            assert actual==formula
                            transitions+=1
    return transitions


def enumerate_midpoints():
    count=0
    largest=F()
    for n in range(2,8):
        for s in range(1,n+1):
            # For a fixed shift each x_i reduces to an integer cutoff. Permutation
            # invariance makes sorted cutoff vectors sufficient. Compare with K/s
            # conditionally, before shift averaging.
            assignments=[(slots,(0,*sorted(slots),n+1))
                         for slots in permutations(range(1,n+1),s)]
            bound=F(n-s,2*n*s)
            for cut in combinations_with_replacement(range(n+1),s):
                total=0
                for slots,ordered in assignments:
                    k=sum(p<=c for p,c in zip(slots,cut))
                    total+=s*(ordered[k]+ordered[k+1]-1)-2*n*k
                bias=F(total,2*n*s*len(assignments))
                assert abs(bias)<=bound
                if cut[-1]==0:
                    assert bias==F(n-s,2*n*(s+1))
                if bound:
                    largest=max(largest,abs(bias)/bound)
                count+=1
    return count,largest


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    print('local transitions',swap_check(),flush=True)
    print('cutoff multisets and max fraction of upper bound',enumerate_midpoints())
