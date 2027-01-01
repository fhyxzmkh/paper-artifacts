param(
    [string] $Packages = (Join-Path $PSScriptRoot '.lake/packages'),
    [switch] $Replay,
    [switch] $ReplayExisting,
    [string] $ReplayFrom = ''
)
$ErrorActionPreference = 'Stop'
$oldPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $modules = @('BitCore', 'BitProbability', 'BitRank', 'BitCount', 'Theorem', 'BitUpper', 'RankSaving', 'SavingScale', 'FirstSaving', 'Rotation', 'UniformSupport', 'SignTails', 'CubeTails', 'MeanBounds', 'Availability', 'Threshold', 'OrderWalk', 'OrderBlocks', 'OrderThreshold', 'OrderVariance', 'OrderMoments', 'OrderMixing', 'OrderGain', 'OrderRecursion', 'OrderTrim', 'OrderBoost', 'WeightedOrders', 'WidthBridge', 'WidthSwitch', 'WidthComparison', 'WidthExchange', 'WidthCoupling', 'WidthMetric', 'WidthLimit', 'ProjectedWidth', 'WidthCompletion', 'WidthSupport', 'WidthOmitted', 'WidthThreshold', 'PartialUpper', 'RankCycles', 'RankFamilies', 'PartialLower', 'TopLists', 'OrderCovariance', 'RankEnergy', 'RotationEnergy', 'SavingCap', 'RankParity', 'RankOrbit', 'RankEdges', 'RankIsolation', 'LinearBound', 'FiniteRank', 'RationalSlice', 'MultiRational', 'MultiGap', 'FillApprox', 'MultiLists', 'DirectionNet', 'MultiNet', 'NetProbability', 'NetConstants')
    $audit = @{
        Theorem = @('bit_lower_bound', 'rank_attained')
        BitUpper = @('bit_upper_bound')
        FirstSaving = @('first_saving_lower', 'first_saving_upper')
        Rotation = @('obstruction_from_ballots')
        UniformSupport = @('uniform_obstruction')
        SignTails = @('first_saving_of_tails')
        CubeTails = @('cube_tail')
        MeanBounds = @('first_saving_of_means')
        Availability = @('capacity_mean', 'first_saving_of_width')
        Threshold = @('cycle_dimension', 'lower_rank_threshold', 'upper_rank_threshold')
        OrderWalk = @('row_bound')
        OrderBlocks = @('weighted_half')
        OrderThreshold = @('half_order_input', 'lower_without_order_assumption')
        OrderBoost = @('win_below')
        WeightedOrders = @('weighted_order_lower', 'weighted_orders_eventual', 'lower_rank_from_ballots')
        WidthBridge = @('bridge_mean')
        WidthComparison = @('Wd.compare')
        WidthCoupling = @('Wd.finite_width')
        WidthMetric = @('Wd.metric_ok')
        WidthLimit = @('Wd.projection_width')
        ProjectedWidth = @('Wd.projected_order_expectation')
        WidthCompletion = @('Wd.max_target')
        WidthSupport = @('Wd.finite_support')
        WidthThreshold = @('Wd.upper_rank_from_rankings')
        PartialUpper = @('Wd.partial_upper')
        RankCycles = @('Wd.shift_cmp', 'Wd.local_cmp', 'Wd.internalTable_free')
        RankFamilies = @('Wd.cycles', 'Wd.same_cols', 'Wd.cycle_sign')
        PartialLower = @('Wd.rotating', 'Wd.partial_lower')
        TopLists = @('Wd.ranks_complete', 'Wd.separated', 'Wd.first_saving_lists')
        OrderCovariance = @('Wd.order_moment')
        RankEnergy = @('Wd.sum_energy', 'Wd.annihilator_size')
        RotationEnergy = @('Wd.order_error', 'Wd.energy_box', 'Wd.saving_from_rotations')
        SavingCap = @('Wd.saving_cap_lists')
        RankParity = @('Wd.alt_both')
        RankOrbit = @('Wd.parity_free', 'Wd.parity_response', 'Wd.parity_main', 'Wd.parity_other')
        RankEdges = @('Wd.kept_card')
        RankIsolation = @('Wd.isolate_edge', 'Wd.diagonal_rank')
        LinearBound = @('Wd.linear_bound_lists')
        FiniteRank = @('Wd.finite_rank_lists')
        RationalSlice = @('Wd.rational_slice')
        MultiRational = @('Wd.match_all', 'Wd.gap_dim', 'Wd.multi_rational')
        MultiGap = @('Wd.approximate_gap', 'Wd.multi_save')
        FillApprox = @('Wd.scalar_approx', 'Wd.fill_approx')
        MultiLists = @('Wd.multi_real', 'Wd.multi_lists')
        DirectionNet = @('Wd.support_radius', 'Wd.net_direction')
        MultiNet = @('Wd.list_target', 'Wd.save_from_net')
        NetProbability = @('Wd.joint_draw', 'Wd.random_net', 'Wd.explicit_gap')
        NetConstants = @('Wd.net_budget', 'Wd.explicit_net_lists')
    }
    $packagesRoot = (Resolve-Path -LiteralPath $Packages).Path
    $manifest = Join-Path (Split-Path (Split-Path $packagesRoot -Parent) -Parent) 'lake-manifest.json'
    $pin = 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
    $deps = (Get-Content -LiteralPath $manifest -Raw | ConvertFrom-Json).packages
    $mathlib = $deps | Where-Object { $_.name -eq 'mathlib' }
    if ($mathlib.rev -ne $pin) { throw "Expected mathlib $pin" }
    $version = lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.37\.0,') { throw "Expected Lean 4.37.0" }
    Write-Output $version
    Write-Output "Mathlib $pin"
    $out = Join-Path $PSScriptRoot '.verify'
    New-Item -Path $out -ItemType Directory -Force | Out-Null
    $libs = Get-ChildItem -LiteralPath $packagesRoot -Directory | ForEach-Object {
        Join-Path $_.FullName '.lake/build/lib/lean'
    } | Where-Object { Test-Path -LiteralPath $_ }
    $env:LEAN_PATH = (@($out) + @($libs)) -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '3'
    if ($ReplayExisting) {
        Write-Output 'Auditing existing local builds'
        foreach ($m in $modules) {
            $built = Get-Item -LiteralPath ".verify/$m.olean"
            $src = Get-Item -LiteralPath "$m.lean"
            if ($built.LastWriteTimeUtc -lt $src.LastWriteTimeUtc) { throw "Stale build for $m" }
        }
        $imports = $modules | ForEach-Object { "import $_" }
        $queries = foreach ($m in $modules) {
            if ($audit.ContainsKey($m)) {
                foreach ($thm in $audit[$m]) { "#print axioms Certificate.$thm" }
            }
        }
        $messages = @($imports + $queries) | lean -j 3 -s 65536 --stdin
        $exitCode = $LASTEXITCODE
        $messages | Write-Output
        if ($exitCode -ne 0) { throw 'Audit import failed' }
        foreach ($thm in $audit.Values) {
            foreach ($item in $thm) {
                if ($messages -notcontains "'Certificate.$item' depends on axioms: [propext, Classical.choice, Quot.sound]") { throw "Check axioms of $item" }
            }
        }
        $Replay = $true
    } else {
    foreach ($m in $modules) {
        Write-Output "Checking $m.lean"
        $messages = lean -j 3 -s 65536 -DwarningAsError=true -o ".verify/$m.olean" "$m.lean"
        $exitCode = $LASTEXITCODE
        $messages | Write-Output
        if ($exitCode -ne 0) { throw "$m failed to compile" }
        if ($audit.ContainsKey($m)) {
            foreach ($thm in $audit[$m]) {
                $ok = "'Certificate.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
                if ($messages -notcontains $ok) { throw "Check the axiom list for $thm" }
            }
        }
    }
    }
    if ($Replay) {
        $replayModules = $modules
        if ($ReplayFrom) {
            $first = [array]::IndexOf($modules, $ReplayFrom)
            if ($first -lt 0) { throw "Unknown replay starting module $ReplayFrom" }
            Write-Output "Incremental replay starting at $ReplayFrom"
            $replayModules = $modules[$first..($modules.Count - 1)]
        }
        $targets = ($replayModules | ForEach-Object { '`' + $_ }) -join ', '
        @(
            'import LeanChecker'
            '#eval do'
            ('  for name in [' + $targets + '] do')
            '    IO.println s!"Replaying {name}"'
            '    replayFromImports name'
        ) | lean -j 3 -s 65536 --stdin
        if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed' }
    }
    Write-Output 'PASS'
} finally {
    $env:LEAN_PATH = $oldPath
    $env:LEAN_NUM_THREADS = $oldThreads
    Pop-Location
}