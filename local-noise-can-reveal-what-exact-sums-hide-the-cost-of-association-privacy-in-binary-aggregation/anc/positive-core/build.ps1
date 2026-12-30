param([string]$Names = 'RatesCore,SharpCore,EdgeCore,WindowsCore,DesignCore,EndpointCore,AuditCore,ReplayCore', [string]$PackagesDir = '../formal-full/.lake/packages', [string]$Frozen = '../formal-full/.lake/build/lib/lean')
$ErrorActionPreference='Stop'
$old=$env:LEAN_PATH
Push-Location $PSScriptRoot
try {
    $libs = @((Get-Location).Path, (Resolve-Path ../positive-bounded).Path, (Resolve-Path ../positive-faces).Path, (Resolve-Path ../positive-channel).Path, (Resolve-Path ../positive-spectrum).Path, (Resolve-Path ../positive-scalar).Path, (Resolve-Path ../positive-review).Path, (Resolve-Path ../regularity-lean).Path, (Resolve-Path -LiteralPath $Frozen).Path)
    $libs += @(Get-ChildItem -LiteralPath $PackagesDir -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'})
    $env:LEAN_PATH = $libs -join [IO.Path]::PathSeparator
    foreach ($name in $Names.Split(',')) {
        lean -j2 -s65536 -DwarningAsError=true -o "$name.olean" "$name.lean" 2>&1 | Tee-Object "$name.log"
        if ($LASTEXITCODE) {throw "Lean failed for $name"}
    }
} finally {
    $env:LEAN_PATH=$old
    Pop-Location
}
