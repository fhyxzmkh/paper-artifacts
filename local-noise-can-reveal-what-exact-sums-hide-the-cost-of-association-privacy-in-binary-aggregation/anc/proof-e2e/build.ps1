param([string]$Names='D1,Simulation,TwoBit,GaussianLink,CountableIID,IntegerCube,LatticeLaw,IntegerBaseline,LatticeBounds,IntegerTable,Endpoints,SignedRates,Triples,BlockChannel,SparseFaces,SparseMoments,SparseSupport,LatticeRecurrence,TableComparison,SparseSpectrum,FullBoundary,AuditE2E',[string]$Prior='',[string]$PackagesDir='')
$ErrorActionPreference='Stop'
Push-Location $PSScriptRoot
$old=$env:LEAN_PATH
try {
 if (!$Prior) { $Prior = ".." }
 $p=(Resolve-Path -LiteralPath $Prior).Path
 if (!$PackagesDir) {
   $PackagesDir=Join-Path $p 'formal-full/.lake/packages'
   if (!(Test-Path (Join-Path $PackagesDir 'mathlib/.lake/build/lib/lean/Mathlib.olean')) -and $env:LEAN37_PACKAGES) {
     $PackagesDir=$env:LEAN37_PACKAGES
   }
 }
 if (!(Test-Path (Join-Path $PackagesDir 'mathlib/.lake/build/lib/lean/Mathlib.olean'))) {throw 'Set -PackagesDir to the mathlib package directory.'}
 $libs=@($PSScriptRoot)
 foreach($d in 'positive-core','positive-bounded','positive-faces','positive-channel','positive-spectrum','positive-scalar','positive-review','regularity-lean','formal-full/.lake/build/lib/lean') {
   $libs+=(Resolve-Path (Join-Path $p $d)).Path
 }
 $libs+=@(Get-ChildItem -LiteralPath $PackagesDir -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'})
 $env:LEAN_PATH=$libs -join [IO.Path]::PathSeparator
 foreach($n in $Names.Split(',')){
   $w=[Diagnostics.Stopwatch]::StartNew()
   Write-Output "Checking $n"
   lean -j3 -s65536 -DwarningAsError=true -o "$n.olean" "$n.lean" *> "$n.log"
   if($LASTEXITCODE){Get-Content "$n.log" -First 120; throw "Lean failed on $n"}
   Write-Output "$n passed $([int]$w.Elapsed.TotalSeconds)s"
 }
} finally {$env:LEAN_PATH=$old;Pop-Location}
