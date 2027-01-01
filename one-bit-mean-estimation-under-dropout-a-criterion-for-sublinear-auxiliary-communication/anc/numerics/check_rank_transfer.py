"""Exact reference coupling for the sign-based rule without a sparse cutoff.
Adapted from checks/multiscale.py. Both representations use the same physical error.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from bisect import bisect_left as left

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"checks"))
from multiscale import block, clusters, error, gamma

def reference_check():
    widths=(8,16)
    J=len(widths)
    comparisons=0
    nonzero=sparse=negative=0
    for ts in clusters() + [[1]*28+[7,25,43,61], [1,3,39]+[63]*29]:
        s=len(ts)
        for other in [0,5,23]:
            direct=ref=energy=budget=Q()
            # Direct expansion in ordinary windows. P(E_r) cancels p_r.
            for k in widths:
                for u4 in range(1,4*(s-k),2):
                    cells,z=block(ts,u4,k)
                    m=len(cells)
                    if not m or 4*max(Counter(cells).values())<=m:
                        continue
                    sparse += int(m*m<k)
                    negative += int(z<0)
                    budget+=Q(k,2*(s-k))
                    for r in range(m+1):
                        h=cells[min(r,m-1) if z>=0 else max(0,r-1)]
                        b=cells.count(h)
                        j=r-left(cells,h)
                        K=left(ts,Q(u4,2))+r
                        e=error(s,u4+4*h,b,j,other,K)
                        direct+=4*z*gamma(k,m,r)*e/(2*(s-k)*J)
            # Reference experiment integrates first over the shared physical
            # position and then the uniform count of high levels in that cell.
            for v4 in range(1,4*(s-1),2):
                before=left(ts,Q(v4,2))
                b=left(ts,Q(v4+4,2))-before
                if not b:
                    continue
                for j in range(b+1):
                    K=before+j
                    e=error(s,v4,b,j,other,K)
                    F=Q()
                    for k in widths:
                        for h in range(k):
                            u4=v4-4*h
                            if not 0<u4<4*(s-k):
                                continue
                            cells,z=block(ts,u4,k)
                            m=len(cells)
                            if not m or 4*max(Counter(cells).values())<=m:
                                continue
                            r=K-left(ts,Q(u4,2))
                            if cells[min(r,m-1) if z>=0 else max(0,r-1)]!=h:
                                continue
                            assert b==cells.count(h)
                            F+=Q(s-1,s-k)*4*z*gamma(k,m,r)*(b+1)
                    ref+=F*e/(2*(s-1)*(b+1)*J)
                    energy+=F**2/(2*(s-1)*(b+1))
            assert ref==direct, (direct,ref)
            assert energy<=64*budget
            nonzero+=int(ref!=0)
            comparisons+=1
    assert nonzero>0 and sparse>0 and negative>0
    print('concentrated windows, sparse and negative counts (incl. repeats)',sparse,negative)
    print('shared-reference equalities',comparisons,'nonzero',nonzero)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    reference_check()
