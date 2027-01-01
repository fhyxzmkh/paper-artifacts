import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
import numpy as np,csv
from pathlib import Path
home=Path(__file__).resolve().parent
a=list(csv.DictReader((home.parent/'analysis/conditional.csv').open()))
mpl.rcParams.update({'font.size':10,'pdf.fonttype':42,'text.color':'#193446','xtick.color':'#385267','ytick.color':'#385267'})
fig,axs=plt.subplots(1,2,figsize=(10.4,4.3),sharey=True)
fig.subplots_adjust(left=.164,right=.968,bottom=.21,top=.77,wspace=.20)
for ax,key,title,col in zip(axs,['orbit','gram_hi'],['Right orbit  /  lower bound','Gram interface  /  upper bound'],['#0a756d','#aa4222']):
    ax.set_title(title,color=col,fontsize=12,fontweight='bold',pad=12)
    for j,c in enumerate(['structured','flip','label','clean']):
        z=np.array([100*float(r[key]) for r in a if r['cond']==c])
        assert len(z)==75
        jitter=np.random.default_rng(j).uniform(-.22,.22,len(z))
        ax.scatter(z,j+jitter,s=12,alpha=.38,color=col,edgecolors='none')
        ax.scatter(np.mean(z),j,marker='D',color=col,s=45,edgecolor='white',linewidth=.9,zorder=4)
        ax.text(.99,j,f'{np.mean(z):.4f}%' if key=='orbit' else f'{np.mean(z):.2f}%',transform=ax.get_yaxis_transform(),ha='right',va='center',weight='bold',fontsize=9)
    ax.set_xlim((-.005,.22) if key=='orbit' else (-2,84))
    ax.set_xticks([0,.04,.08,.12,.16] if key=='orbit' else [0,15,30,45,60])
    ax.set_yticks(range(4),['Synthetic bias','Sign reversal','Label reversal','Clean'])
    ax.grid(axis='x',color='#c9d4dc',alpha=.6,lw=.65)
    ax.set_axisbelow(True)
    for side in ['top','left','right']:ax.spines[side].set_visible(False)
    ax.spines['bottom'].set_color('#b3c3cd')
    ax.tick_params(axis='y',length=0,pad=10)
fig.text(.16,.925,'Bounds on conditional spectral action loss',fontsize=15,weight='bold')
fig.text(.16,.045,'Loss (%) on different scales    /    75 snapshots per row    /    Diamonds and labels show means',fontsize=10)
for ext in ['pdf','png']:fig.savefig(home/('conditional_plot.'+ext),dpi=145)

