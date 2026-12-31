"""Run the six finite checks with Python 3.10+ and no dependencies."""
from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent
for name in ('votes','rounds','partition','ordering','allocation','mixed'):
    print('---',name,'---',flush=True)
    subprocess.run([sys.executable,'-B',name+'.py'],cwd=here,check=True)
print('All finite checks passed. No asymptotic claim is certified here.')
