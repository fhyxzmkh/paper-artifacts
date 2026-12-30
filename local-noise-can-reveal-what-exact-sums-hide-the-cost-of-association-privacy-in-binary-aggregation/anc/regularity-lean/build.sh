#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
export LEAN_PATH="$root:$(cd ../formal-full && lake env printenv LEAN_PATH)"
for name in Algebra Bases Channel Overlap Density Score ProductLaw Mean Bias Variance Moments Risk Reduction Contraction Geometry Bilinear Pairs Diagonal Linear Single GaussianGain NormalBound Sequence Separation General Faces FourthControl Boundary Audit D1
do
  lean -j2 -s65536 -DwarningAsError=true -o "$name.olean" "$name.lean" 2>&1 | tee "$name.log"
done
