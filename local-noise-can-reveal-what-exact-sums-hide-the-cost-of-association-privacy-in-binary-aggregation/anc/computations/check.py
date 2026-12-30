"""Cross-check the supplied paper tables with the CSVs. Run after the experiment scripts."""
from pathlib import Path
import csv,re
from decimal import Decimal as D
from fractions import Fraction as F
root=Path(__file__).resolve().parent
def read(name):
    with (root/name).open() as f:
        return list(csv.DictReader(f))
text=(root/'tables.txt').read_text(encoding='utf8')
tables=[]
for tab in text.split(r'\midrule')[1:]:
    t=tab.split(r'\bottomrule')[0].strip()
    tables.append([[x.strip() for x in line.split('&')] for line in t.split('\\\\') if line.strip()])
assert list(map(len,tables))==[5,4,4]
for r,z in zip(tables[0],read('exact.csv'),strict=True):
    T,n,h=(int(s.replace(',','')) for s in r[:3])
    assert [T,n,h]==[int(z[t]) for t in ('T','n','h')]
    assert int(re.findall(r'\d+',r[3])[-1])==int(z['leakage_bits'])
    assert F(r[4])>=F(T*T-36,144*n)
    assert F(r[5])<=(F(267,1000)-F(1,T))**2/4
g=read('replication/FL-joint/gaussian.csv')
for r,z,v in zip(tables[1],read('replication/FL-joint/certified.csv'),g,strict=True):
    assert int(r[0])==int(z['eps'])==int(float(v['eps']))
    for s,k in zip(r[1:3],['c','m']):
        assert abs(D(s)-D(v[k]))<D('0.0000005')
    lo,hi=map(D,re.findall(r'\d+\.\d+',r[3]))
    assert lo<=D(z['premium_low'])<=D(z['premium_high'])<=hi
data=read('replication/FL-frontier/minimax.csv')
assert len(data)==60 and max(float(a['gap']) for a in data)<1.13e-7
for r in tables[2]:
    d={a['method']:float(a['upper']) for a in data if a['T']=='64' and a['n']==r[0].replace(',','')}
    for i,k in enumerate(['cap','pair','triple','four','iid'],1):
        assert abs(float(r[i])-d[k])<5e-7
    assert abs(float(r[-1])-d['triple']/d['cap'])<5e-4
print('All three appendix tables checked, including outward rounding of the closed-form witnesses.')

from baselines.additive import interval
from baselines.approx_zero import CASES, lower_bound, pure_lower, exp_upper
from math import comb, factorial


def threshold_risk(e, t, n):
    # Bound the best gain over ALL nonconstant upper tails. Each tail
    # has positive first moment and gain increasing in its density ratio.
    low = sum(F(e**k, factorial(k)) for k in range(41))
    high = exp_upper(e)
    mass = moment = 0
    g1 = g2 = F(0)
    for i in range(t):
        b = comb(t, i)
        mass += b
        moment += b*(t-2*i)
        assert moment > 0
        def gain(R):
            return (R-1)*moment/(t*(2**t+(R-1)*mass))
        g1, g2 = max(g1, gain(low)), max(g2, gain(high))
    return (1/g2**2-1)/(4*n), (1/g1**2-1)/(4*n)

baseline_table = (root/'baselines/table2.txt').read_text(encoding='utf8')
rows = [s.strip().rstrip('\\').split('&') for s in baseline_table.strip().splitlines()]
for r,z,case in zip(rows,read('baselines/compare.csv'),CASES,strict=True):
    e,t,n,cap,mask = case
    assert [int(x.replace('{,}','')) for x in r[:3]] == [e,t,n]
    assert [int(z[x]) for x in ('eps','T','n')] == [e,t,n]
    values = [F(x.strip().replace(r'\textbf{','').replace('}',''))/1000 for x in r[3:]]
    pure, approx, additive, clipped, ours, threshold = values
    lo,hi = interval(e,t,n)
    assert additive-F(1,10**6) < lo <= hi <= additive
    assert (hi < pure) == (t == 256 and n == 2**20 and e in (2,4))
    lower, upper = threshold_risk(e,t,n)
    assert threshold-F(1,10**6) < lower <= upper <= threshold
    assert pure <= pure_lower(t,n,e) < pure+F(1,100000)
    assert approx <= lower_bound(t,n,e,cap) < approx+F(1,1000000)
    assert ours == F(mask,10**6) and approx > F(5,2)*ours
    for key, upper in zip(('clipped','mask','threshold'),(clipped,ours,threshold)):
        assert upper-F(1,10**6) < F(z[key]) <= upper
    assert F(z['leakage_bits']) >= 40
    assert F('6.1') < F(z['clipped'])/F(z['mask']) < F('10.5')
print('All six Table 2 comparisons checked, including integer noise, both lower bounds and exhaustive threshold intervals.')
