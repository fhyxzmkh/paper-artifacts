$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    Set-Location -LiteralPath (Join-Path $PSScriptRoot 'formal-full')
    lake exe cache get
    if ($LASTEXITCODE -ne 0) { throw 'Fetching mathlib cache failed' }
    lake build Paper
    if ($LASTEXITCODE -ne 0) { throw 'Paper build failed' }
    foreach ($stage in @('regularity-lean','positive-review','positive-scalar','positive-spectrum','positive-channel','positive-faces','positive-bounded','positive-core')) {
        Set-Location -LiteralPath (Join-Path $PSScriptRoot $stage)
        & ./build.ps1
        if ($LASTEXITCODE -ne 0) { throw "Build failed for $stage" }
    }
} finally {
    Pop-Location
}

