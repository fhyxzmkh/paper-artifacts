from pathlib import Path
import numpy as np, csv
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
home=Path(__file__).resolve().parent
mpl.rcParams.update({'pdf.fonttype':42,'font.size':10,'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,'axes.edgecolor':'#94a3b8','text.color':'#192d44','axes.labelcolor':'#192d44','xtick.color':'#33485c','ytick.color':'#33485c'})
records=list(csv.DictReader((home.parent/'analysis/right_orbit.csv').open()))
fig,axes=plt.subplots(1,2,figsize=(10,4.25),sharey=True)
fig.subplots_adjust(wspace=.11,left=.17,right=.98,bottom=.19,top=.82)
for ax,m,title in zip(axes,['ctm','rfa'],['Coordinate trimming','Euclidean RFA']):
    ax.axvline(0,color='#263f53',lw=1)
    ax.set_xlim(-85,108)
    ax.set_xticks([-80,-50,-20,0,20,50,80,100])
    ax.grid(axis='x',color='#94a3b8',alpha=.24)
    ax.set_axisbelow(True)
    ax.set_title(title,weight='bold',fontsize=12,pad=11)
    ax.set_yticks([3,2,1,0],['Clean','Label reversal','Sign reversal','Synthetic bias'])
    ax.tick_params(axis='y',length=0,pad=12)
    ax.set_ylim(-.55,3.55)
    for y,cond in enumerate(['structured','flip','label','clean']):
        for j,(alpha,col) in enumerate(zip(['0.1','0.5','1.0'],['#006e71','#a64623','#6052a8'])):
            vals=[]
            for s in ['907','911','919','929','937']:
                v=[100*(float(r['mixed_'+m])-float(r['raw_'+m])) for r in records if (r['cond'],r['alpha'],r['seed'])==(cond,alpha,s)]
                assert len(v)==5
                vals.append(np.mean(v))
                assert -85 < vals[-1] < 108
            pos=y+.23*(1-j)
            ax.plot([min(vals),max(vals)],[pos]*2,c=col,lw=1,alpha=.48)
            ax.scatter(vals,[pos]*5,facecolors='white',edgecolors=col,s=16,lw=1,zorder=3)
            ax.scatter(np.mean(vals),pos,marker='D',color=col,s=27,zorder=4,label=(r'$\alpha=$'+alpha if y==0 else None))
fig.legend(*axes[0].get_legend_handles_labels(),loc='upper center',frameon=False,ncol=3,bbox_to_anchor=(.57,1.01))
fig.text(.57,.046,'Change in relative action loss (percentage points, mixed minus raw)',ha='center',fontsize=10.5)
for suffix in ['pdf','png']:fig.savefig(home/('orbit.'+suffix),dpi=140)


