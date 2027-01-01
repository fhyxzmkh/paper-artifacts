param([string]$Packages)
$ErrorActionPreference = 'Stop'
$expected = 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
if (-not $Packages) {
  $Packages = Join-Path $PSScriptRoot '.lake/packages'
}
$lib = (Resolve-Path -LiteralPath $Packages).Path
$rev = git -C (Join-Path $lib 'mathlib') rev-parse HEAD
if ($rev -ne $expected) {throw "Expected mathlib $expected, found $rev"}
$outDir = Join-Path $PSScriptRoot '.lake/checked'
New-Item -ItemType Directory -Force -Path $outDir | Out-Null
$oldPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
  $parts = Get-ChildItem -Directory -LiteralPath $lib | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
  $env:LEAN_PATH = (@($outDir) + $parts) -join [IO.Path]::PathSeparator
  $tool = (Get-Content -LiteralPath 'lean-toolchain' -Raw).Trim()
  $exe = Join-Path $HOME ('.elan/toolchains/' + $tool.Replace('/', '--').Replace(':', '---') + '/bin/lean.exe')
  if (-not (Test-Path -LiteralPath $exe)) { $exe = 'lean' }
  $version = & $exe --version
  if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.37\.0,') {throw "Unexpected Lean version $version"}
  Write-Output $version
  Write-Output "Mathlib revision $rev"
  foreach ($name in 'Game','Bounds','Bridge','Scan','FourRows','Covariance','Gaussian','Draw','Realize','PublicRoster','PublicLower','Quadratic','VectorEnergy','Carry','Offline','Price','LongHorizon','WeightedDepth','Participation','UserDepth','Slab','TreeBill','Pieces','CausalTree','Adaptive','Benchmark','Threshold') {
    $src = "$name.lean"
    if (Select-String -Quiet -LiteralPath $src -Pattern '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b') {
      throw "Review forbidden declaration or escape in $src"
    }
    $result = & $exe -DwarningAsError=true -o (Join-Path $outDir "$name.olean") $src 2>&1
    $code = $LASTEXITCODE
    $result
    if ($code -ne 0) { throw "Elaboration failed in $src" }
    $list = @($result | Where-Object {$_ -match "depends on axioms"})
    $claims = @(Select-String -LiteralPath $src -Pattern '^#print axioms ')
    if ($claims.Count -eq 0 -or $claims.Count -ne $list.Count) {throw "Audit count mismatch in $src"}
    foreach ($line in $list) {
      if ($line -notmatch '\[propext, Classical.choice, Quot.sound\]$') {throw "Unexpected axioms $line"}
    }
    $result | Set-Content -LiteralPath (Join-Path $outDir "$name.audit.txt") -Encoding utf8
  }
} finally {
  $env:LEAN_PATH = $oldPath
  Pop-Location
}
