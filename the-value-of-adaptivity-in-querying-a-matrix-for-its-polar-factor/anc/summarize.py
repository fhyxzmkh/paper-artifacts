"""Describe paired, per-input regrets and generate paper figure."""
import numpy as np, csv
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from pathlib import Path
from collections import defaultdict
from scipy.stats import t
root=Path(__file__).resolve().parent
data=defaultdict(dict)
for r in csv.DictReader((root/'trials.csv').open()):
    p,j,c=map(int,[r['p'],r['draw'],r['cost']])
    mode={p*p//4:0,p*p-(p//8)**2:8,p*p-(p//16)**2:16}[c]
    key=(p,r['law'],mode,r['rule'])
    assert j not in data[key]
    data[key][j]=float(r['loss'])
assert len(data)==4*3*15 and sum(map(len,data.values()))==3600
def values(k):
    x=data[k]
    assert len(x)==(8 if k[0]==512 else 24)
    return np.array([x[i] for i in range(len(x))])
with (root/'summary.csv').open('w',newline='') as f:
    out=csv.writer(f)
    out.writerow(['p','law','den','method','draws','regret','se','scaled','paired_vs','gain','lo','hi','wins'])
    for k in sorted(data):
        p,law,m,name=k
        x=values(k)
        base='sequential' if not m else 'difference'
        z=x-values((p,law,m,base))
        h=t.ppf(.975,len(x)-1)*z.std(ddof=1)/np.sqrt(len(z))
        out.writerow([*k,len(x),x.mean(),x.std(ddof=1)/np.sqrt(len(x)),x.mean()*max(m*m,1),base,z.mean(),z.mean()-h,z.mean()+h,int((z>0).sum())])
for p in (256,512):
    for law in ['Gaussian','Quantile','Flat']:
        print(p,law,[(k[3],round(values(k).mean()*max(k[2]**2,1),5)) for k in data if k[:2]==(p,law) and k[2]!=8])
fig,ax=plt.subplots(1,2,figsize=(7.05,2.45))
plt.rcParams.update({'pdf.fonttype':42})
u=np.linspace(0,1,1001);al=8/(3*np.pi)
v=1-np.sqrt(np.maximum(0,1-2*u))
A=1-np.where(u<=.5,np.sqrt(v)*(1-v/3)/al,np.pi/4+(1-np.pi/4)*np.maximum(2*u-1,0)**.75)
B=1-np.sqrt(u)
navy='#183251';sea='#00786B';red='#BC501E'
a,b=ax
a.fill_between(u,A,B,color='#ABE0CF')
a.plot(u,B,color=navy,lw=1.7);a.plot(u,A,color=sea,lw=1.7)
a.annotate('Fixed optimum',(.42,1-np.sqrt(.42)),(.48,.66),fontsize=8,color=navy,arrowprops=dict(arrowstyle='-',color=navy,lw=.8))
a.annotate('Adaptive upper bound',(.33,A[330]),(.055,.095),fontsize=8,color=sea,arrowprops=dict(arrowstyle='-',color=sea,lw=.8))
a.set(xlabel='Fraction measured',ylabel='Relative regret',xlim=(0,1),ylim=(0,1),xticks=[0,.25,.5,.75,1])
a.set_title('A   The value of feedback',loc='left',color=navy,fontsize=10,weight='bold')
for name,color,mark,lab,off in [('top',navy,'s','Skip strong modes',-.03),('difference',sea,'o','Differences',.03)]:
    xx=np.arange(4)+off
    vs=[values((p,'Gaussian',16,name))*256 for p in [64,128,256,512]]
    b.errorbar(xx,[x.mean() for x in vs],yerr=[x.std(ddof=1)/np.sqrt(len(x)) for x in vs],color=color,marker=mark,linewidth=1.3,ms=4,capsize=2,label=lab)
b.axhline(2/27,color=sea,lw=1,ls=':')
b.axhline(3*np.pi/64,color=red,lw=1,ls='--')
b.text(1.05,.154,'Orthogonal lower bound',color=red,fontsize=7.4)
b.text(2.8,.044,'2/27',color=sea,fontsize=7.6)
b.set(xticks=range(4),xticklabels=['64','128','256','512'],xlabel='Matrix side',ylabel='Regret / missing fraction',ylim=(0,.347),xlim=(-.28,3.32))
b.legend(loc='upper center',ncol=2,fontsize=7,frameon=False,columnspacing=.9,handlelength=1.5)
b.set_title('B   Gaussian inputs at fixed budget',loc='left',color=navy,fontsize=10,weight='bold')
for a in ax:
    a.spines[['right','top']].set_visible(False);a.tick_params(labelsize=8);a.grid(axis='y',color='#e3e9ec',lw=.55);a.set_axisbelow(True)
    a.xaxis.label.set_size(8.5);a.yaxis.label.set_size(8.5)
fig.tight_layout(pad=.45,w_pad=1.6)
fig.savefig(root/'comparison.pdf',metadata={'CreationDate':None})

with (root/'finite_rows.tex').open('w') as f:
    for name,label in [('random','Random omissions'),('corner','Fixed corner'),('weak','Skip weak modes'),('top','Skip strong modes'),('sum','Pair sums'),('difference','Pair differences')]:
        xs=[values((256,law,16,name)).mean()*256 for law in ['Gaussian','Quantile','Flat']]
        cols=['0' if abs(x)<1e-10 else f'{x:.4f}' for x in xs]
        f.write(label+' & '+' & '.join(cols)+r'\\'+'\n')
