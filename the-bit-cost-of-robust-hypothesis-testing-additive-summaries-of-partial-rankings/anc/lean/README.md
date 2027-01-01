# Bit cost of additive summaries

This Lean 4 project proves the lower and upper bit bounds in the **Bit cost** theorem of *The Bit Cost of Robust Hypothesis Testing: Additive Summaries of Partial Rankings* and proves the two-sided first-saving scale for top-d lists. The finite rank bounds are in [FiniteRank.lean](FiniteRank.lean). The conditional reduction for several directions is in [MultiLists.lean](MultiLists.lean). See [the ranking theorem](#partial-rankings-and-the-first-saved-dimension) and [the finite width proof](projected-width.pdf). The converse starts at [`Certificate.bit_lower_bound`](Theorem.lean). For every full-radius sequence there are constants $C$ and $n_0$ such that

$$
    b_n\ \ge\ r\log_2 n-C \qquad (n\ge n_0).
$$

All parameters of the testing problem are fixed as $n$ grows. Both the abelian group and the additive encoder may change with $n$. The theorem applies to integer sums with arbitrarily large weights, including the base-$(n+1)$ encoding. It charges for the lossless representation of the aggregate given the free table. A server that sees every report and releases only a final decision falls outside this model.

## What the definitions mean

| File | Definitions and results |
| --- | --- |
| [Theorem.lean](Theorem.lean) | `Pairs` indexes unordered pairs using a linear order. The alphabet and hypothesis set are finite. Every law has full support and every pair has total variation distance $\Delta>0$. The rational table has a row of ones. `changes_mass` relates surplus counts to normalized $\ell_1$ distance. `errorSet` uses the integer budget $\lfloor n\epsilon\rfloor$. |
| [BitProbability.lean](BitProbability.lean) | `Source` models unit integer histograms with the specified mean. Pairwise independence, identical distribution and integrability suffice. `concentration` uses Mathlib's strong law. `safe_of_full` excludes collisions between sufficiently close types from opposite classes. Its pairwise budgets are in $\ell_1$ units, twice the replacement fraction. |
| [BitRank.lean](BitRank.lean) | `Signs` imposes $\lvert g_i\rvert\le1$ and $y_i g_i=\lvert y_i\rvert$ for $y=P_a-P_b$. `rankCost` minimizes the real stacked rank minus the table rank. `rank_attained` proves attainment. `real_kernel` expands a real null vector over a rational basis and clears denominators. |
| [BitCount.lean](BitCount.lean) | `states` takes the largest number of distinct aggregate values among histograms with the same free table. `bits` takes the integer ceiling logarithm in base two. `fits_bits` constructs lossless indices separately for each table value. |
| [BitCore.lean](BitCore.lean) | `state_bound` proves that for some positive integer $c$, eventually $2^{b_n}\ge(\lfloor n/c\rfloor+1)^r$. `from_state_to_bits` takes logarithms. |

## Proof route

Suppose there are too few states along a sequence of sample sizes. Fix an ultrafilter refining the tail filter of this sequence. Consider the subspace of vectors $v$ for which every real multiple of $v$ is a limit, along this same filter, of normalized integer differences killed by both observations. A decrease in the distance between two laws along such a vector would give an exact collision near their midpoint. Rounding one histogram and adding the exact integer difference preserves both observations. Full support ensures eventual nonnegativity. Separation now supplies one admissible score for each pair, all vanishing on this subspace.

Select $r$ integer directions invisible to the free table with linearly independent score images. On a grid in these directions, too few states force a nonzero collision of size $o(n)$. Its normalized direction has a unit limit along the filter. Integer multiples of the collision approximate every real multiple of that limit. The limit must therefore lie in the common subspace, contradicting injectivity of the score map on the grid span.

This argument proves the claimed inequality independently of the sequence of projections used in the paper. It does not check the individual steps of that proof.

## Scope of the formalization

`FullRadius` requests a common deterministic decoder sequence for each fixed $0\le\epsilon<\Delta/2$, with certification failure tending to zero for every class. This is the decoder formulation of the paper's minimax criterion. For finitely many classes one can take an optimizing decoder at each $n$ because only finitely many observations are reachable. Conversely, a finite maximum of errors tending to zero tends to zero. This equivalence is an interpretation of the hypothesis and is outside the Lean proof. The input is a stream of unit histograms. Whole-report replacements are represented by the sum of surplus counts, without simulating edits of ordered lists.

## Integer upper bound

[BitUpper.lean](BitUpper.lean) proves `Certificate.bit_upper_bound`. It uses the same `rankCost`, `FullRadius` and `bits` as the converse. For fixed laws and table it constructs one sequence of additive maps to $\mathbb Z^r$ with full radius and, for sufficiently large $n$,

$$
 b_n \le r\log_2 n + r\log_2\log_2 n+C .
$$

The proof factors the score map on the kernel of the table through $\mathbb R^r$. It floors each coefficient after scaling by $\log_2 n$. This variant of the paper's rounding scheme has coordinate error at most $n$ in an aggregated, scaled sum. Continuity of the score reconstruction implies that any two legal types with identical observations have vanishing score difference. A decoder selects the unique compatible class on the separated sets. The state bound counts integer vectors in a box and uses the conditional ceiling logarithm. The construction is existential and gives no runtime bound.

## Partial rankings and the first saved dimension

**[TopLists.lean](TopLists.lean) proves both implications for the actual alphabet.** The entry point is `Certificate.Wd.first_saving_lists`. The proof has no extra width, attainment, graph, or ballot assumptions. The two implications are parts 1 and 2 of the manuscript's rank theorem.

Let $s=K-d$, $D=\binom{K-1}{2}$, and fix positive $a,b$ with $a^4<2/\pi$ and $b^4>2\pi$. For all sufficiently large $K$, uniformly over $3\le d\le K$,

$$
\begin{aligned}
s\le aK^{3/4}&\implies r=m_*=D,\\
s\ge bK^{3/4}&\implies r\le m_*<D .
\end{aligned}
$$

The theorem allows any grouping determined by the displayed set. Apply `one_group` for the global table and `set_group` for the support-specific table. Each includes a total count. Unused rows are zero. The two constants leave a gap, so this result determines the order of the first saving without identifying a sharp constant.

### Translating the statistical model

A report `ListD k d` is an injection from positions to labels. `listRanks` extends its inverse arbitrarily on omitted labels. The score vector in `first_saving_lists` is indexed by zero-based positions. It has a constant omitted tail (`tailConst`). The displayed scores are pairwise distinct and differ from the omitted value (`strictList`). For the manuscript take $C=\binom Kd (d-1)!$, use $p_{t+1}/C$ for position $t<d$, and $u=1/(dC)$ for every omitted position. These choices give the per-report laws. Only score comparisons matter to the rank theorem. Probability normalization, full support and common TV distance for this particular generative model are separate from the rank statement. The general bit theorems use their own statistical assumptions.

| Proof step | Source |
| --- | --- |
| Uniform bridges, pairwise switches and interpolation | [WidthBridge](WidthBridge.lean), [WidthSwitch](WidthSwitch.lean), [WidthComparison](WidthComparison.lean) |
| Swapping steps, coupling and the projected metric | [WidthExchange](WidthExchange.lean), [WidthCoupling](WidthCoupling.lean), [WidthMetric](WidthMetric.lean) |
| Explicit finite bound and asymptotic expectation | [WidthLimit](WidthLimit.lean), [ProjectedWidth](ProjectedWidth.lean) |
| Opposite completions of ties, finite rational candidates and omitted edges | [WidthCompletion](WidthCompletion.lean), [WidthSupport](WidthSupport.lean), [WidthOmitted](WidthOmitted.lean) |
| Saving a rational direction | [WidthThreshold](WidthThreshold.lean), [PartialUpper](PartialUpper.lean) |
| Reciprocal ordering, cyclic ballots and equal marginals | [RankCycles](RankCycles.lean), [RankFamilies](RankFamilies.lean), [PartialLower](PartialLower.lean) |
| Actual lists, separation and the combined theorem | [TopLists](TopLists.lean) |

### Intermediate reductions

| Formal statement | What it proves |
| --- | --- |
| [Threshold.lean](Threshold.lean) | `lower_rank_threshold` and `upper_rank_threshold` state the two implications for integer $K,d$. The reduced incidence map is onto by using a star at the root. Rank-nullity gives $D=\binom{K-1}{2}$. |
| [RankSaving.lean](RankSaving.lean) | `rank_chain`, `no_saving` and `save_one` compare real and rational scores, test the entire low-rank image by duality and construct rational fillings with a strictly smaller image. |
| [SavingScale.lean](SavingScale.lean) | `boundary k` is the real power $k^{3/4}$. The finite comparisons hold eventually, uniformly in the omission count. The strict constant conditions are written as fourth-power inequalities. |
| [FirstSaving.lean](FirstSaving.lean) | `Instance` records the rational baseline and residual modulo the table. `cyclic_contrasts` sums over all supports using one global order. The upper reduction uses one draw for all reports. |
| [Rotation.lean](Rotation.lean) and [UniformSupport.lean](UniformSupport.lean) | `uniform_obstruction` gives equality of both costs and $\dim W$ for $s\le aK^{3/4}$, $a^4<2/\pi$, given `Ballots` and `WeightedOrders`. The latter is discharged in the next row. The proof establishes the forward and reverse pivot identity, controls exposure on ties and counts uniform supports exactly. |
| [WeightedOrders.lean](WeightedOrders.lean) | `lower_rank_from_ballots` removes the weighted-order assumption at the original constant. Its remaining inputs are `GraphModel`, `Simple` and `Ballots` for an `Instance`. `simple_pairs` provides simplicity for the canonical ordered representatives of unordered pairs. |
| [CubeTails.lean](CubeTails.lean), [SignTails.lean](SignTails.lean) and [MeanBounds.lean](MeanBounds.lean) | `cube_tail` proves the bounded-differences estimate on a uniform sign cube by induction. The remaining files control the maximum target and each support separately and take a union bound over all omitted sets. |
| [Availability.lean](Availability.lean) | `capacity_mean` derives a uniform lower bound on expected rational filling capacity. `first_saving_of_width` proves strict rational saving for $s\ge aK^{3/4}$, $a>0$, $a^4>2\pi$, given `WidthModel`. |

### The weighted ordering lemma

[English proof](weighted-orders.pdf) · [LaTeX source](weighted-orders.tex) · [Kernel log](preprint-verification.log)

`Certificate.weighted_order_lower` states that every fixed $b<\sqrt{2/\pi}$ works for all sufficiently large vertex sets, uniformly in the real weights on a simple oriented edge set. Its output is an injective real ranking. Assigning a weight of zero to missing pairs and taking one representative per unordered pair gives the manuscript's formulation. For a matrix with both orientations, `Certificate.win_below` proves the same inequality with both mass and score counted twice. No divergence assumption enters either result.

The proof uses finite sign averages. It is a separate derivation of the statement of the weighted-order lemma and does not certify the original appendix's singular-value truncation or Gaussian replacement steps.

- `OrderWalk` proves the sharp row estimate from Wallis' inequality. `OrderBlocks` and `OrderThreshold` give a direct finite bound with half the asymptotic constant.
- `OrderMoments` and `OrderTrim` control the row norms and remove the influence of high-norm vertices. `OrderVariance` and `OrderMixing` prove the variance and weighted-correlation estimates for the smoothed response.
- `OrderGain` rounds fractional group assignments. `OrderRecursion` combines internal orders and controls the effect of unbalanced groups. `OrderBoost` raises the asymptotic constant by iteration.
- `WeightedOrders` recovers strict orderings and supplies `weighted_orders_eventual` to the existing lower threshold theorem. It uses a global order on $K$ vertices before restriction to each support.

The limiting assertion does not assert a finite-size inequality with $b=\sqrt{2/\pi}$, or that the limiting lower constant is optimal.

### Projected-order width

[English proof](projected-width.pdf) · [LaTeX source](projected-width.tex)

The finite comparison uses independent signs and uniform balanced walks. For every $K\ge1$ and $\lambda>1$, `Wd.width_finite` yields

$$
\mathbb E Z_1\le \frac{8\lambda}{\log\lambda}K\log K
 + \lambda\sqrt{\pi/2}\,K\sqrt{K+3}.
$$

The logs here are natural. For each fixed $c>\sqrt{\pi/2}$, `Wd.projected_order_expectation` gives $\mathbb E Z_1\le c K^{3/2}$ eventually. Two opposite tie refinements bound every target. A finite set of rational near-maximizers for each omitted set suffices for the upper argument. The proof takes a supremum before the finite selection, so it needs no rational LP attainment theorem.

### Finite rank bounds

[English proof](finite-rank.pdf) · [LaTeX source](finite-rank.tex) · [Audit](preprint-verification.log)

For all $3\le d\le K$ put $s=K-d$, $D_j=\binom{j-1}2$, $D=D_K$, $B=\binom K2$ and $c=\binom s2$. Under the list and table assumptions above, `Certificate.Wd.finite_rank_lists` in [FiniteRank.lean](FiniteRank.lean) proves

$$
\frac{(d-2)(2K-d-1)}{2}\le r\le m_*\le D,\qquad
D-r\le\frac{3c^2}{B}\left(\frac{D}{D_d}\right)^2.
$$

The first inequality in Lean is multiplied by two. With $0<\alpha$ and $\alpha K\le d-2$, the same theorem gives $D-m_*\le D-r\le 3s^4/(\alpha^4K^2)$. In particular if $d\ge\lambda K$ with fixed $\lambda>0$, take $\alpha=\lambda/2$ for $K\ge4/\lambda$.

- [RankParity](RankParity.lean), [RankOrbit](RankOrbit.lean), [RankEdges](RankEdges.lean), [RankIsolation](RankIsolation.lean) and [LinearBound](LinearBound.lean) implement the six-report contrast for each retained edge. Restricting the image to those edges gives a surjection.
- [OrderCovariance](OrderCovariance.lean) proves the exact second moment on circulations for a uniform global permutation. [RankEnergy](RankEnergy.lean) bounds the dimension of the missing subspace via a sum of squared norms. [RotationEnergy](RotationEnergy.lean) aggregates the rotations across all supports before taking this moment. [SavingCap](SavingCap.lean) converts the resulting inequality to the binomial formula. This shorter route proves the rank bound without the manuscript's conditional covariance calculation for the error exponent.

### Several directions, conditional on a strict gap

`Certificate.Wd.multi_lists` in [MultiLists.lean](MultiLists.lean) proves $r\le m_*$ and $m_*+h\le D$ from `listGap` for a common real matrix $A$ with $h$ rows. For every report $i$ and nonzero real direction $v$, the condition requires a circulation $x$ supported on omitted pairs, bounded by one in absolute value, with $\langle v,A(x-R_i)\rangle>0$. Here $R_i$ is the projected baseline. The witness may depend on the report and direction. The matrix in the manuscript is the transpose of the matrix used here.

1. [FillApprox](FillApprox.lean) shrinks each real witness into the strict box and approximates its entries by one rational-linear scalar map that preserves incidence and zero coordinates.
2. [MultiGap](MultiGap.lean) uses compactness of the unit sphere and finiteness of reports to replace the common matrix by a rational one.
3. [RationalSlice](RationalSlice.lean) eliminates equality constraints one at a time by rational convex combinations and a separating slope argument. [MultiRational](MultiRational.lean) obtains simultaneous exact corrections for every report, proves full row rank on the circulation space and applies rank-nullity.

### From a finite net to a common matrix

[DirectionNet.lean](DirectionNet.lean) proves two Euclidean estimates. A support bound $b$ on an $\eta$-net gives a norm bound $b/(1-\eta)$ for every candidate. A lower bound $a$ on the same net therefore extends to $a-\eta b/(1-\eta)$ in every direction. [MultiNet.lean](MultiNet.lean) uses two completions of each list to control its target and applies this estimate to the actual omitted pairs. Its conclusion is $m_*+h\le D$.

[NetProbability.lean](NetProbability.lean) proves the common-draw argument for any probability space. It charges the maximum over all orders once, and each combination of an omitted set and net direction once. The random events may be dependent. [NetConstants.lean](NetConstants.lean) proves the following explicit implication for the rank part of Section 7.

- The numerical assumptions are $s\ge1000$, $s^2\ge50000K$, $2048h\le s^2$, and a $1/64$-net of at most $129^h$ points.
- The probability that the largest projected target exceeds $0.33s^2$ is at most $1/2$. For each fixed omitted set and unit direction, the probability of failure of the support test on $[0.348s^2,0.45s^2]$ is at most $2\exp(-s(s-1)/400)$.
- The formal argument proves that the sum of the failure bounds is strictly below one, that the inradius exceeds $0.34s^2$, and that the table admits a rational score family of rank at most $D-h$. The numerical assumptions hold eventually in the paper's explicit range since $s\ge2K^{3/4}$ and $s\le K$.

### Scope

The finite inequalities and both sides of the first saving are direct results for lists. The several-direction argument is a conditional theorem with the net and the two probability bounds as inputs. Section 7 supplies the Gaussian estimates and the volumetric net argument. The bounded-remainder criterion, the error exponents and the uniform dictionary construction are proved in the paper. Appendix D lists the formally verified statements.

## Reproduction

Lean 4.37.0 and the Mathlib revision in `lakefile.toml` are pinned. With Elan and a fresh source checkout, run the following commands in this directory.

```sh
lake update
lake exe cache get
lake build
```

With a matching prebuilt Mathlib checkout, PowerShell can also compile all 63 modules directly and replay their declarations using Lean's kernel. Pass the path of the checkout's `.lake/packages` directory. The default uses this project's own dependencies.

```powershell
./Verify.ps1 -Replay
# Alternatively, use an existing dependency cache
./Verify.ps1 -Packages 'D:/path/to/project/.lake/packages' -Replay
```

The script reads the dependency manifest, writes build products to `.verify/`, treats warnings as errors and checks the axiom lists of the main results. The expected list is `[propext, Classical.choice, Quot.sound]`. The optional replay uses the same Lean kernel with imported dependencies. It does not provide an independent implementation of the kernel.

## Verification record

[The verification log](preprint-verification.log) records the axiom checks for 80 selected declarations and the kernel replay of all 63 modules on Lean 4.37.0. [claims.tsv](claims.tsv) maps the preprint results to declarations, files and lines. The build products are excluded. `Verify.ps1 -Replay` rebuilds the sources before replay. `-ReplayExisting` reuses an existing `.verify` directory after checking source timestamps.