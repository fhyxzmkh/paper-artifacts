param([string]$PackageDir = "")
$ErrorActionPreference = "Stop"
$oldPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $rev = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
    $log = [System.Collections.Generic.List[string]]::new()
    $version = (& lean --version) -join " "
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.37\.0\b') {throw $version}
    $log.Add($version)
    $log.Add("mathlib $rev")
    if (!$PackageDir) {
        if (Test-Path -LiteralPath ".lake/packages/mathlib") { $PackageDir = ".lake/packages" }
        else { throw "Run lake update and lake exe cache get in formal first." }
    }
    $pkg = (Resolve-Path -LiteralPath $PackageDir).Path
    $manifest = Join-Path $pkg "../../lake-manifest.json"
    $ml = (Get-Content -Raw -LiteralPath $manifest | ConvertFrom-Json).packages |
        Where-Object { $_.name -eq "mathlib" }
    if ($ml.rev -ne $rev) { throw "Wrong mathlib revision in Lake manifest" }
    $env:LEAN_PATH = ((Get-ChildItem -Directory -LiteralPath $pkg |
        ForEach-Object { Join-Path $_.FullName ".lake/build/lib/lean" }) -join [IO.Path]::PathSeparator)
    $cache = New-Item -ItemType Directory -Force -Path ".lake/build/onebit"
    $env:LEAN_PATH += [IO.Path]::PathSeparator + $cache.FullName
    $count = 0
    foreach ($name in "Spacing","Parity","Count","Difference","Scales","Swap","Converse","Fluctuation","Pairs","Coverage","CountLaw","Signal","Tree","Roster","Unbiased","RiskFloor","Proposal","LocalCost","Urn","GridCost","Segment","GridDual","Exchange","Midpoint","Criterion","WordChannel","PublicInfo","TestScores","ResidualTest","PhysicalInput","ResidualMean","LocalCertificate","AuxiliaryBridge","CountPosterior","ChannelSlice","FrameScores","FrameBridge","CountBayes","BranchAverage","WindowAtoms","AdjacentCounts","AveragedCounts","OrdinaryWindow","OrdinaryMixture","ProjectionLaw","ProjectionEnergy","OrdinaryPay","RealizedWindow","FullProjection","LevelDraw","AdjacentDraw","LevelMixture","WindowGeometry","RiskTransfer","UniformBudget","GridPhase") {
        $file = "$name.lean"
        $src = Get-Content -LiteralPath $file -Raw -Encoding UTF8
        if ($src -match '\b(sorry|admit|axiom\s+\w+\s*:|native_decide|unsafe)\b') {throw "Manual check needed in $file"}
        $names = [regex]::Matches($src, '(?m)^theorem ([\w.]+) ')
        if ($names.Count -lt 1) { throw "Empty proof file $file" }
        $log.Add("$file SHA256 " + (Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash)
        $olean = @()
        if ($name -in "Scales","Fluctuation","Count","Swap","Exchange","Converse","WordChannel","Difference","PublicInfo","Signal","ResidualTest","PhysicalInput","ResidualMean","LocalCertificate","TestScores","AuxiliaryBridge","CountPosterior","ChannelSlice","FrameScores","FrameBridge","CountBayes","WindowAtoms","AdjacentCounts","AveragedCounts","OrdinaryWindow","OrdinaryMixture","ProjectionLaw","ProjectionEnergy","OrdinaryPay","RealizedWindow","Midpoint","LevelDraw","AdjacentDraw") { $olean = @("-o",(Join-Path $cache.FullName "$name.olean")) }
        $out = & lean -j3 -s 65536 -DwarningAsError=true @olean $file 2>&1
        if ($LASTEXITCODE -ne 0) {throw ($out -join [Environment]::NewLine)}
        $lines = ($out -join " ")
        foreach ($match in $names) {
            $thm = "Dropout." + $match.Groups[1].Value
            $rx = "'" + [regex]::Escape($thm) + "' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
            if ($lines -notmatch $rx) { throw "Missing audit for $thm. $lines" }
            $deps = $Matches[2]
            $log.Add($Matches[0])
            foreach ($a in ($deps -split ',')) {
                if ($a.Trim() -notin "","propext","Classical.choice","Quot.sound") {throw "Unexpected axiom $a"}
            }
        }
        $count += $names.Count
        Write-Output "$file PASS ($($names.Count))"
    }
    $log.Add("PASS $count theorems")
    $log | Set-Content -LiteralPath "axioms.txt" -Encoding UTF8
    Write-Output "PASS $count theorems"
} finally {
    $env:LEAN_PATH = $oldPath
    Pop-Location
}
