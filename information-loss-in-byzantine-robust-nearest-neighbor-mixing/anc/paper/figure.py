import csv,numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':8,'pdf.fonttype':42})
with open('../audit/summary.csv') as fp:rows=list(csv.DictReader(fp))
with open('../audit/paired.csv') as fp:seeds=list(csv.DictReader(fp))
fig,(a,b)=plt.subplots(1,2,figsize=(6.7,2.29),gridspec_kw={'width_ratios':[1,1.27]})
fig.subplots_adjust(left=.074,right=.985,bottom=.235,top=.80,wspace=.56)
ink='#173851';teal='#087864';rust='#B84823'
for ax in a,b:
    ax.spines[['right','top','left']].set_visible(False)
    ax.grid(axis='y' if ax is a else 'x',color='#e1e6eb',lw=.6)
    ax.tick_params(length=0,pad=4)
    ax.set_axisbelow(True)
    ax.spines['bottom'].set_color('#a9b6bc')
a.set_title('A   Identical spectra',loc='left',fontweight='bold',color=ink,pad=9)
P=np.arange(1,65)
a.plot(P,.1225*np.sqrt(P)/(.49*np.sqrt(P)+.25)*100,color=rust,lw=1.6)
a.plot(P,np.zeros_like(P),color=teal,lw=1.7)
a.axhline(25,color=ink,ls=':',lw=.8)
a.set(xticks=[1,16,32,48,64],yticks=[0,10,20,25],xlim=[1,64],ylim=[-1,27],xlabel='Block size $P$',ylabel='Relative loss (%)')
a.text(9,15,'Frobenius mixing',color=rust,fontsize=7.4)
a.text(9,2.2,'Nuclear mixing',color=teal,fontsize=7.4)
b.set_title('B   Equal nuclear norms',loc='left',fontweight='bold',color=ink,pad=9)
b.axvline(0,color=ink,ls=':',lw=.8)
for i,r in enumerate(rows):
    x=[float(s['delta']) for s in seeds if s['dataset']==r['dataset']]
    b.scatter(x,i+np.linspace(-.105,.105,5),s=10,color='#83bdb5',zorder=2)
    b.plot([float(r['lo']),float(r['hi'])],[i,i],color=teal,lw=1.4)
    b.scatter(float(r['delta']),i,marker='D',s=18,color=teal,zorder=3)
b.set(yticks=[0,1,2],yticklabels=['CIFAR-10','CIFAR-100','Fashion-MNIST'],ylim=[2.5,-.5],xlim=[-.45,5.35],xticks=[0,1,2,3,4,5],xlabel='F-screen minus nuclear NNM (pp)')
fig.savefig('mechanism.pdf',bbox_inches='tight',pad_inches=.035)
fig.savefig('mechanism.png',dpi=180,bbox_inches='tight',pad_inches=.035)
