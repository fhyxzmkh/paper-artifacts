"""Regenerate the two-batch diagram. All counts refer to scalar answers."""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Polygon, FancyArrowPatch
from pathlib import Path
plt.rcParams.update({'pdf.fonttype':42,'font.family':'DejaVu Sans','font.size':8})
navy='#19374e'; teal='#00796d'; slate='#466375'; pale='#eef3f5'
p,t=256,64
h=p//t
m=min(t//4,(p-t)//h)
n=p-h*m
assert (h,m,n,h*m*t,n*t)==(4,16,192,4096,12288)
fig,ax=plt.subplots(figsize=(7.42,2.77))
fig.subplots_adjust(left=0,right=1,top=1,bottom=0)
ax.set(xlim=(0,742),ylim=(277,0))
ax.set_aspect('equal');ax.axis('off')
def label(x,y,s,size=8,color=navy,b=False,ha='center',rot=0):
    ax.text(x,y,s,va='center',ha=ha,color=color,fontsize=size,
            weight='bold' if b else 'normal',rotation=rot)
def box(x,y,w,h,fc,ec='none',lw=.65):
    ax.add_patch(Rectangle((x,y),w,h,facecolor=fc,edgecolor=ec,linewidth=lw))
label(135,16,'1   Measure four rectangles',9.2,navy,True)
label(135,41,'256 right directions',7.8,slate)
x,y,S=39,56,192
box(x,y,S,S,pale)
for j in range(h):
    box(x+48*j,y+12*j,48,12,navy)
for j in range(1,h):
    ax.plot([x+48*j]*2,[y,y+48],lw=.42,color='white')
    ax.plot([x,x+S],[y+12*j]*2,lw=.42,color='white')
ax.plot([x,x+S],[y+48]*2,color=navy,lw=.72)
box(x,y,S,S,'none',navy)
label(20,80,'64',8,navy,True)
label(20,176,'192 rows',8,slate,rot=90)
label(135,175,'Rows left for batch 2',7.7,slate)
label(135,264,'4 × 16 × 64 = 4,096',8.1,navy,True)
label(366,16,'Feedback',9.2,navy,True)
label(366,78,'64 orthonormal rows',8.1,navy,True)
label(366,95,'from the four row polars',7.5,slate)
ax.add_patch(FancyArrowPatch((253,127),(479,127),arrowstyle='-|>',lw=1.1,mutation_scale=11,color=teal))
label(366,151,'Choose a basis for their',7.8,slate)
label(366,169,'192-dimensional',8.2,teal,True)
label(366,187,'right complement',8.2,teal,True)
label(604,16,'2   Measure a cyclic mask',9.2,navy,True)
label(604,41,'192 new right directions',7.8,slate)
x,y,S=508,56,192
box(x,y,S,S,pale)
# A single staircase polygon per region avoids raster seams between adjacent rows.
def step_edge(beg,end,offset):
    return [(x+i+offset,y+j) for i in range(beg,end) for j in (i,i+1)]
path=step_edge(0,n,0)+[(x+n,y+n),(x+n,y+n-t)]+step_edge(0,n-t,t)[::-1]
ax.add_patch(Polygon(path,closed=True,fc=teal,ec='none'))
wrap=[(x,y+n-t),(x,y+n)]+step_edge(n-t,n,t-n)[::-1]
ax.add_patch(Polygon(wrap,closed=True,fc=teal,ec='none'))
box(x,y,S,S,'none',navy)
label(720,152,'192 rows',8,slate,rot=90)
label(604,264,'192 × 64 = 12,288',8.1,teal,True)
assert sum(abs(sum(x0*y1-x1*y0 for (x0,y0),(x1,y1) in zip(poly,poly[1:]+poly[:1])))/2 for poly in (path,wrap))==n*t
fig.savefig(Path(__file__).resolve().parent/'two-batches.pdf',metadata={'CreationDate':None,'Creator':'Matplotlib'})
