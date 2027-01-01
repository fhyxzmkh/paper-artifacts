from pathlib import Path
import hashlib, os, re, shutil, subprocess, tempfile, tomllib, sys
from concurrent.futures import ThreadPoolExecutor
base=Path(__file__).resolve().parent
os.chdir(base)
groups=[['Basic'],['Upper','Collision','Residual','Graph','Spectrum','Game','Weights','TraceBound'],
        ['Medoid','Lower','Trade','Stable','Gram','Conditional','Ratio','SingularFrame','PlaneSplit','QuaternionRows'],
        ['Moments','Tests','Tangent','PlaneChain','GraphReport'],['Decoder','PairGame','Bridge','GraphCollision','SmallKernel','PlaneClose'],
        ['RowModel','BaseGram','House','GraphGap','SquareBall'],
        ['ActionBall','Unused','OrderedFrame','FixedPair','GraphLimit','PairLoss'],
        ['RowValue','GraphSeparation','GraphReadout'],['Wide','RotateRows','AlignRows','RateSlab','WeakFrame'],
        ['Diagonal','SlabNear','SlabLoss','SlabMoments'],['Water','SlabLaw','IsoBlocks'],
        ['Mirror','Average','WaterSupport','RateLaw','NuclearPenalty','IsoHead'],
        ['SymGame','CapPair','ProjectWater','RateEndpoint','CertificateRows','IsoTail','Spin'],
        ['Concrete','FiberCompact','HullCompact','SpectralCertificate','OrderedTurn','UniformRate','IsoMix'],
        ['FullDomain','OrderedSeries','GramPenalty','StrictSlope','IsoExact'],
        ['ConditionalValue','ConcreteSpectral','StrictPath','IsoSpectrum','NuclearMed'],
        ['StrictContinuity','IsoRecover'],['StrictRate','SpinGrid'],
        ['SpinPath','SpinGroups'],['SpinSep','SpinSpectrum','SpinStable','SpinValue'],
        ['SpinGap','NuclearSpread'],['SpinSpread'],['StrictIso'],['StrictRisk']]
if {x.stem for x in base.glob('*.lean')}!={m for group in groups for m in group}:
    raise ValueError('Lean source list differs from the audit plan')
packages=Path(sys.argv[1] if len(sys.argv)>1 else '.lake/packages').resolve()
def run(c,wd=base,env=None):
    p=subprocess.run(c,cwd=wd,env=env,capture_output=True,encoding='utf8')
    if p.returncode: raise RuntimeError(p.stdout+p.stderr)
    return (p.stdout+p.stderr).strip()
rev=run(['git','rev-parse','HEAD'],packages/'mathlib')
pin=tomllib.loads(Path('lakefile.toml').read_text('utf-8-sig'))['require'][0]['rev']
if rev!=pin: raise ValueError(rev)
out=[run(['lean','--version']),'Mathlib HEAD '+rev]
names=[]
with tempfile.TemporaryDirectory() as temp:
    root=Path(temp)
    shutil.copy('lean-toolchain',root)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([temp]+[str(d/'.lake/build/lib/lean') for d in packages.iterdir() if d.is_dir()]))
    def build(m):
        return run(['lean','-o',m+'.olean',m+'.lean'],root,env)
    for group in groups:
        for m in group:
            src=Path(m+'.lean')
            shutil.copy(src,root)
            s=src.read_text('utf-8-sig')
            if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s): raise ValueError(src)
            names+=re.findall(r'^(?:lemma|theorem) (\w+)',s,re.M)
            out.append(hashlib.sha256(src.read_bytes()).hexdigest()+'  '+src.name)
        with ThreadPoolExecutor(3) as pool:
            for log in pool.map(build,group):
                if log: out.append(log)
        print('OK',group,flush=True)
    audit=''.join('import '+m+'\n' for group in groups for m in group)+''.join('#print axioms NNM.'+n+'\n' for n in names)
    (root/'Audit.lean').write_text(audit,encoding='utf8')
    lines=run(['lean','Audit.lean'],root,env)
    if len(names)!=len(set(names)): raise RuntimeError('duplicate theorem in audit list')
    for name in names:
        match=re.search(r"'NNM\."+name+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",lines)
        if not match or (match[1] and set(re.split(r',\s*',match[1]))-{'propext','Classical.choice','Quot.sound'}):
            raise RuntimeError(lines)
    out.extend([lines,f'PASS {len(names)} named lemmas and theorems'])
    Path('audit.txt').write_text('\n'.join(out)+'\n',encoding='utf8')
    print(out[-1])






