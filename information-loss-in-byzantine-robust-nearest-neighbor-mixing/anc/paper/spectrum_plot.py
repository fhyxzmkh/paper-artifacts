from pathlib import Path
import csv,numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
base=Path(__file__).resolve().parent
data=list(csv.DictReader((base.parent/'analysis/spectral_verified.csv').open()))
mpl.rcParams.update({'font.size':10,'pdf.fonttype':42,'text.color':'#163044','xtick.color':'#385267','ytick.color':'#385267','axes.labelcolor':'#163044'})
fig,(a,b)=plt.subplots(1,2,figsize=(10.6,4.75),gridspec_kw={'width_ratios':[1,1.08]})
fig.subplots_adjust(left=.075,right=.965,bottom=.16,top=.80,wspace=.34)
colors=['#147778','#3559a6','#a76b04','#b33b36']
a.plot([0,65],[0,65],color='#7a8fa3',ls='--',lw=1.1)
for i,(cond,label) in enumerate(zip(['clean','label','flip','structured'],['Clean','Label reversal','Sign reversal','Synthetic bias'])):
    r=[v for v in data if v['cond']==cond]
    x,y=[100*np.array([float(t[k]) for t in r]) for k in ['gram_lo','verified']]
    a.scatter(x,y,color=colors[i],s=19,alpha=.65,edgecolor='white',linewidth=.3)
    vals=np.sort((x-y).clip(0))[::-1]
    b.barh(3-i,np.mean(vals),color=colors[i],height=.52)
    b.text(np.mean(vals)+.016,3-i,f'{np.mean(vals):.3f}',va='center',color=colors[i],weight='bold')
    b.text(.01,3-i+.34,label+'   '+str(sum(vals>.01))+'/75',fontsize=9,va='bottom')
a.annotate('39.85 to 23.96',xy=(39.85,23.95),xytext=(37,10),arrowprops=dict(arrowstyle='->',color='#a5412e'),fontsize=9,color='#a5412e')
a.set(xlim=(-1.5,66),ylim=(-1.5,66),xticks=range(0,61,15),yticks=range(0,61,15),xlabel='Gram loss, lower bound (%)',ylabel='Spectral loss, upper bound (%)')
b.set(ylim=(-.55,3.91),xlim=(0,.92),yticks=[],xlabel='Mean certified reduction (percentage points)')
for ax in [a,b]:
    for side in ['top','right','left']:ax.spines[side].set_visible(False)
    ax.spines['bottom'].set_color('#a5b5c1')
    ax.set_axisbelow(True)
    ax.grid(axis='x',color='#d7dfe4',lw=.6)
fig.text(.075,.92,'Certified reductions in relative action loss',fontsize=15,weight='bold')
fig.text(.075,.855,'Below the diagonal, spectra improve the guarantee. Counts use a 0.01 percentage point threshold.',fontsize=10)
for ext in ['pdf','png']:fig.savefig(base/('spectrum_plot.'+ext),dpi=140)

