"""Audit the kernel dependencies of every named theorem and lemma.
Run inside 'lake env' with the pinned mathlib. No prebuilt local .olean files are used."""
from pathlib import Path
import concurrent.futures as futures
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
GROUPS=[('Gram','Rounds','Probes','Constants','Decoder','Posterior','Heat','Spectral','Projectors','RowVariance'),
        ('Chain','Packing','Cutoff','Transcript','Hessian','DiagonalHeat','TraceLimit','Transport','ProductHeat','RankOne','Window','Frequency'),
        ('TracePairs','GaussianMoments','Quantile','TraceVariance','Entry','AveragedHeat'),
        ('PairLaw','Ensemble','Resolvent'),
        ('GaussianSix','ActualGram','GaussianEntries','Jacobi','GaussianRotation'),
        ('Dilation','GaussianTrace','MatrixBounds','EigKernel'),
        ('MeanGram','CenteredTrace','GaussianNuclear','LogDetHeat','HaarOrbit'),
        ('CenteredMoment','HistoryHeat',),
        ('BatchCov','PolicyEnergy', 'QuarterLaw', 'PlaneMix'),
        ('CutGeometry','PolicyReward', 'QuarterDensity'),
        ('SpectralTrim','GramTests','MatrixReward', 'BatchMean'),
        ('OrthoCols','CropMean','BlockHistory','PriorRisk', 'BatchProcess'),
        ('TrimFirst','BlockLaw','Typical',),
        ('OneBatch','BatchSpend','Empirical', 'ResolventDiagonal'),
        ('ShiftBound','CompactLaw', 'ProbeNet'),
        ('CenterDistance','NuclearTails', 'QuantileDual'),
        ('BlockStep','RowAreas', 'SpectralClass'),
        ('MinimaxBound','SpectralExcess','FeedbackCurve'),
        ('RankFloor','RawDecision'),
        ('Endpoints',),
        ('FiniteCapture', 'BatchFrame', 'SeedBudget'),
        ('WhiteCapture',),
        ('BatchHard',),
        ('BatchNecessity',)]
ALLOWED={'propext','Classical.choice','Quot.sound'}
def check(ok,msg):
    if not ok: raise RuntimeError(msg)
def one(root,name,env):
    f=root/(name+'.lean')
    src=f.read_text(encoding='utf8')
    check(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by)\b',src),name)
    names=re.findall(r'^(?:theorem|lemma) ([\w.]+)',src,re.M)
    targets=re.findall(r'^#print axioms Polar\.([\w.]+)',src,re.M)
    check(names==targets and len(set(names))==len(names),name+' declaration list')
    cmd=['lean','-j2','-s65536','-DwarningAsError=true','-o',name+'.olean',f.name]
    proc=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                        encoding='utf8',errors='replace')
    check(proc.returncode==0,proc.stdout)
    out=re.findall(r"'Polar\.([\w.]+)' depends on axioms: \[([^\]]*)\]",proc.stdout)
    check(sorted(k for k,_ in out)==sorted(names),name+' missing axiom output: '+proc.stdout)
    for k,ax in out:
        check(set(ax.split(', '))<=ALLOWED,k+' unexpected axiom '+ax)
    return name, len(names),hashlib.sha256(f.read_bytes()).hexdigest(), proc.stdout
def main():
    ver=subprocess.check_output(['lean','--version'],cwd=ROOT,encoding='utf8').strip()
    check('version 4.37.0,' in ver,ver)
    print(ver,flush=True)
    total=0
    with tempfile.TemporaryDirectory(prefix='polar-lean-') as t:
        temp=Path(t)
        env=dict(os.environ)
        env['LEAN_PATH']=os.pathsep.join([t]+[str((ROOT/k).resolve()) for k in
              env.get('LEAN_PATH','').split(os.pathsep) if k and (ROOT/k).resolve()!=ROOT])
        shutil.copyfile(ROOT/'lean-toolchain',temp/'lean-toolchain')
        for group in GROUPS:
            for n in group:shutil.copyfile(ROOT/(n+'.lean'),temp/(n+'.lean'))
        for group in GROUPS:
            with futures.ThreadPoolExecutor(max_workers=3) as pool:
                tasks=[pool.submit(one,temp,n,env) for n in group]
                for job in tasks:
                    n,count,digest,out=job.result()
                    total+=count
                    print(n+'.lean',count,digest,flush=True)
                    print(out.strip(),flush=True)
    print('PASS',total,'named declarations in',sum(map(len,GROUPS)),'files')
if __name__=='__main__':main()
