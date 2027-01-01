# Lean verification scope for Theorems 1 through 3 and Appendices F through H

This document maps the checked mathematical statements to the manuscript. Read the hypotheses of the named declarations before interpreting a check. The modules use namespace NNM. A Lean proof with a hypothesis certifies the implication. The audit does not certify that a particular numerical array satisfies its hypotheses.

## Theorem 1, nuclear loss after Frobenius selection

Start with **nuclear_frobenius_rate** in UniformRate.lean. This is the square case q=1, r=2 with P positive and matrix size P+1. U contains the f corrupt clients, D contains f honest clients and the remaining m clients are honest. Set h=m+f. The decoder may be tailored to these sets. The rule must be a fixed function of the ordered distances and return h nearest indices. The proof does not require a particular choice among tied nearest sets. The record includes the chosen indices, mixed reports and every ordered product $X_i^\top X_j$. These products determine the individual and difference column Grams as well as the Frobenius Gram.

- RateSlab and SlabNear use the concrete matrix $\operatorname{diag}(s c_i I_P,v_i)$ with $s=\pm1$, $c_i=a-b\mathbf 1_{i\in U}$, and last entries $0,1,1/2$ on the three groups. The squared cross distance is $Pb^2+1/4$. When it is below one, every neighborhood contains U and its signal cancels if $ha=fb$. The ordered products coincide by direct multiplication.
- SlabMoments evaluates the honest ordered pair sum and the centered sum of squared Frobenius distances as $2mf$ and $mf/h$. The risk denominators are therefore $2mf/(h(h-1))$ and $mf/h^2$.
- SlabLoss defines nuclear loss as the maximum pairing with a Euclidean contraction. Testing with $\pm\operatorname{diag}(I_P,0)$ gives a lower bound for unrestricted square outputs, including outputs with off-diagonal entries. SlabLaw and RateLaw integrate the two-world inequality on any probability space with the corresponding losses integrable. The maximum is taken after integration. The worse sign may depend on the moment.
- RateEndpoint sets $b=t/\sqrt P$, $a=fb/h$ and takes the left limit at $\sqrt{3/4}$. UniformRate applies the same nearest-neighbor rule to both worlds and proves that simultaneous uniform risk bounds with constants C and K imply
$$ C \ge \frac{\sqrt{3/4}\sqrt P (h-1)}{2m}, \qquad K \ge \frac{3Pf}{4m}. $$

The combined declaration assumes both moment guarantees for one decoder and integrability of both powers. The fixed-instance lemma panel_lower handles each power separately. No measurability or integrability is inferred for arbitrary algorithms. UniformRate allows repetitions. The strict extension below rules them out. General Schatten exponents, rectangular padding and the outer infimum over decoders remain outside these declarations.

### Deterministic strict-cutoff extension for Frobenius selection

**Status.** StrictRate.lean proves strict_frobenius_rate for q=1, r=2 in the square model. The risk assumptions are restricted to arrays with no ties in any distance row. StrictSlope and StrictPath prove eventual absence of ties. StrictContinuity preserves strict comparisons and proves continuity of both dispersions. The rule must be defined on all distance inputs arising from reports, including tied ones. The decoder risk bounds and integrability are only used at untied inputs.

Fix the sets and parameters of UniformRate.lean. Number clients injectively by nonnegative integers $i$ and write $L_i$ for the original last coordinate in $\{0,1/2,1\}$. Choose $0<t<\sqrt{3/4}$, $P\ge1$, $b=t/\sqrt P$, $a=fb/h$ and $c_i=a-b\mathbf{1}_{i\in U}$. Use the matrices

$$X_i^s(\varepsilon)=\operatorname{diag}(s c_i I_P,L_i+\varepsilon 2^i),\qquad s\in\{-1,1\}.$$

The powers of two serve only as a deterministic existence argument. These perturbations are not recommended as a floating-point test generator.

#### Avoiding all ties

The squared distance from i to j is the polynomial
$$d_{ij}(\varepsilon)=P(c_i-c_j)^2+(L_i-L_j+\varepsilon(2^i-2^j))^2.$$
For distinct j and k the quadratic coefficient of $d_{ij}-d_{ik}$ is nonzero. Equality would require either $2^j=2^k$ or $2^j+2^k=2^{i+1}$. The latter cannot occur since two distinct powers of two have two nonzero binary digits in their sum. This also covers the comparison with the center itself. There are finitely many triples, so finitely many exceptional positive values of $\varepsilon$. For arbitrarily small positive nonexceptional values all reports are distinct and each row has no distance ties.

#### The observations and signal persist

At $\varepsilon=0$ the squared cross distance is $t^2+1/4<1$. Every honest center strictly prefers every corrupt client to every member of the opposite honest cluster. Every corrupt center strictly prefers its own group to every honest client. There are finitely many such strict comparisons and they persist for small enough perturbations. The cardinality argument of include_U therefore forces all corrupt clients into every neighborhood. The two signs share the same matrix of distances and hence the same neighborhoods. The first block cancels by $ha=fb$ and all ordered products $(X_i^s)^\top X_j^s$ are independent of s. The second coordinate of the honest mean shifts equally in both worlds. The two nuclear test actions used in slab_losses ignore that coordinate, so the unnormalized lower bounds $Pa$ and $(Pa)^2$ are unchanged.

#### Passing to the rate

For each perturbation separately the decoder receives a common transcript in the two worlds. Apply the pointwise inequalities and integrate the chosen moment whenever it is integrable. For any uniform guarantee on the strict class, its constant times the corresponding honest dispersion must dominate the unchanged lower bound. Both honest dispersions are continuous finite expressions in the reports and converge to $2mf/[h(h-1)]$ and $mf/h^2$ as $\varepsilon$ tends to zero. They are positive at the limit. Passing to the limit in these scalar inequalities and then increasing t to $\sqrt{3/4}$ gives the two coefficients, separately if desired. Neither the selected sets nor the decoder outputs have to converge.

The polynomial argument uses the Frobenius squared distance. It does not extend by this calculation to operator-norm selection.

## Theorem 2, equal spectra and exact two-world action loss

The declarations below use the same reports doubleX. Choose disjoint D and U of size f with 3f at most n and f positive. Set h=n-f, P positive, $0<\beta<1/2$ and $a=f\beta/h$. Thus $0<a\le\beta/2$ and $ha=f\beta$. The implementation puts the two small coordinates first and the sign-bearing identity block last. This simultaneous reordering does not affect the geometry. The declarations take the relevant count and balance conditions explicitly.

- **iso_spectrum** proves that each column Gram is diagonal and gives the sum of an arbitrary scalar function on its diagonal. An indicator function reads off the multiplicity at any value, including coincident values. The diagonal is the multiset of squared singular values. Its entries are $0,1/4$, and P copies each of $a^2/P$ and $(\beta-a)^2/P$.
- **iso_mix** takes any fixed list of h nearest neighbors per center for the positive sign. It proves that this list remains valid under the negative sign, the mixed matrices agree, and every ordered product $X_i^\top X_j$ agrees. The two distance arrays are identical by iso_dist. A common deterministic tie rule therefore supplies the same lists. The theorem does not select a specific sorting implementation.
- **tips_center**, **twin_action** and **iso_exact** give the two optima against a spectral-ball action, including an attaining common action. The exact loss is $a\sqrt P/(\beta\sqrt P+(h-2f)/(2h))$. The scalar b in iso_exact denotes beta. The pair_loss predicate quantifies over deterministic contractions. For a randomized shared decision, taking its mean gives the same expected linear payoffs by convexity. This interpretation is separate from the Lean action statement.
- **iso_nuclear_sep** and **iso_recover** prove that nuclear selection and a medoid return the honest mean. The general theorem majority_medoid proves uniqueness of the minimizing matrix given a strict majority of identical reports. These statements concern nuclear medoids. They do not analyze coordinate trimming.

## Theorem 3, a rational-circle construction

The main declaration **strict_iso** in StrictIso.lean quantifies over P and a finite client set with a specified corrupt subset U, $1\le f$ and $3f\le n$. It constructs both worlds and their common neighborhoods. All bounds hold on the same pair. This is an alternative proof of the existential statement. It does not certify the particular angle intervals or the numerical implementation in the paper.

### Construction and gap

Use the unit direction $((1-r^2)/(1+r^2),2r/(1+r^2))$. SpinPath.lean uses seeds $1,6/5,-1,23$ in the order A0, A1, D, U. Up to a common quarter turn these are the rational centers in SpinGrid.lean. The two-column block scales the direction and its perpendicular by 1/2 and 1/100. The contribution of that block to squared Frobenius distance is 2501/10000 times the squared chord. The other two blocks add $z=\beta^2+(\beta-2a)^2$ exactly on honest versus corrupt pairs. Here $\beta=42/100$ and $0\le z\le 2\beta^2$.

The excluded group is A0 for centers in D, and D for every other center. Both excluded groups have size f. The selected h clients include every member of U. The split includes the case of empty A1. For any center the squared distance to an excluded point exceeds that to any retained point by more than 61/10000 at the centers. SpinStable perturbs the parameters injectively, with every squared chord changing by less than 1/10000. It also keeps the A1 directions close enough to their reference point to control dispersion at small f/h. SpinGap deduces the strict 3/1000 margin for ordinary Frobenius distances. The comparison is across the cutoff. Ties within either side are allowed.

### Observations and risks

Each matrix is a unit of the square matrix ring. The common multiset of squared singular values is given by gramDiag and specSum, with the small pair now $1/4,1/10000$. The reports are distinct within each sign. All ordered column cross products and all mixed matrices coincide between signs. The nuclear-distance result applies to every nearest-set selection of size h and any minimizing medoid. The worst relative action loss on this pair is at least $a\sqrt P/(\beta\sqrt P+51/100)$.

SpinSpread proves the sums before normalization. Dividing by $h(h-1)$ and h gives the bounds $5f/h$ and $9f/h$. The honest means differ by $2a\sqrt P$ in nuclear norm. Separately **spin_risk** in StrictRisk.lean integrates the two-world inequalities for any common random output with integrable losses. Its conclusion writes the lower bounds as products of the claimed coefficients and the preceding dispersion bounds. Substituting the common decoder output and dividing yields $\beta\sqrt P/5$ and $\beta^2(f/h)P/9$. The outer minimax quantifiers over algorithms are a mathematical interpretation.

The optional standard-library script theory/check_spin_grid.py recomputes the rational center comparisons and the slack calculation. It does not construct the perturbed reports. Lean proves their existence.

## Fixed graph and Gram fiber

- NNM.row_recover in Graph.lean gives exact recovery from supplied row coefficients. Gram.lean proves row_witness by projecting onto the orthogonal complement of the span of the rows. With client Euclidean space as the ambient space it gives a hidden direction with strictly positive target overlap.
- gram_fiber is an equivalence in a real inner product space for arbitrary finite lists of linear measurements. SameGram fixes all original pairwise inner products. The forward direction derives the norm and every observed inner product. In the reverse direction reflection through the hyperplane orthogonal to the difference of the original and requested means simultaneously preserves Gram and every ordered mixed row. Reflection also works for the identity case. In a Frobenius realization, squared distances are determined by Gram and hence so is the deterministic neighbor graph. Recomputing the neighbor graph is outside this Lean statement.

## Theorem 8 and the additional measurement guarantee

The two entry points are **graph_recovery** in GraphReadout.lean and **graph_separation** in GraphSeparation.lean. The first derives the decoding coefficients from row membership for every square matrix size. In the second, given any mixing matrix W and the honest uniform weights w outside its row space, we construct two families of invertible square matrices of order n+4k. The honest set has at least three elements. All clients are distinct within each family. Both families yield the same ordered mixed outputs. The honest means differ. The theorem quantifies over k after choosing the constants determining the margin and the loss.

### What information remains identical?

For **every** real coefficient vector p, the two sums A and B of reports with those same weights satisfy

$$ A^\top A = B^\top B. $$

In particular the choice of a coordinate vector gives the individual result and the difference of two such vectors gives the pairwise result. One may even query the right Gram matrix of an arbitrary weighted sum. The two worlds give identical answers for every common query. This follows from the linearity of the construction and a block identity, without reconstructing individual SVDs. Equality of the matrices implies equality of their eigenvalues and hence of singular values of the corresponding sums. This last interpretation uses the definition of singular values. Lean checks the matrix equality directly.

This does not give equality of the sums themselves for arbitrary p. Indeed taking the honest weights separates them. Nor does the identity assert equality of each ordered cross product of two reports. Polarization only gives the symmetric combination of the cross products. The stronger conclusion concerns this particular family.

For example, an observer may know the honest set and request the entire right Gram matrix of the honest mean itself. This still leaves the two actions in conflict. More generally, if the observer selects each new coefficient vector using the common release and previous replies, induction gives identical transcripts for every finite number of queries. For randomized queries, couple the random seeds. This protocol interpretation is a paper corollary of the quantified equality. The Lean declaration quantifies over coefficient vectors and does not implement protocols or random seeds.

### Alternative construction checked by Lean

1. **BaseGram, House, OrderedFrame.** Let d be a symmetric, nonnegative array with zero diagonal. Ties may be broken. Set $R_{ij}=(1+d_{ij})^{-1}$. The matrix $nI+R$ is positive semidefinite by summing $2x_iR_{ij}x_j\geq -x_i^2-x_j^2$. Normalize by $n+1$ and factor to obtain unit vectors $v_i$. For distinct indices their inner products are strictly between zero and one and decrease strictly with d. The unscaled reflections $D_i=I-2v_i v_i^\top$ have squared distances $8(1-\langle v_i,v_j\rangle^2)$. The diagonal comparison is handled separately. This construction uses an identity block Gram of I, whereas the manuscript normalizes the base reflections by the square root of n. Constants therefore need not equal those of the numerical construction.
2. **SmallKernel, PlaneSplit, PlaneChain, PlaneClose.** Choose a hidden direction x with positive target overlap a and every squared coordinate at most 1/4. For the planar coordinates use squared lengths $L_i=1-x_i^2$. To split a prescribed resultant u of squared length C into two vectors of squared lengths A and B, put $d_0=(C+A-B)/2$ and $e=\sqrt{AC-d_0^2}$. The first vector is $(d_0u+e u^\perp)/C$ and the second is the remainder. All three squared lengths lie in $[3/4,1]$, so the radical is real. Recursively peel off one vector until two remain. To close the polygon, reserve one honest client and ask the others to sum to its negative. Clients outside the honest set only need the length constraint.
3. **QuaternionRows, GraphReport, GraphCollision, GraphGap, FixedPair.** The four-dimensional block has column Gram equal to the squared coefficient length times the identity. Repetition and block sums preserve this identity. The new block has squared Frobenius norm $t^2$. Its squared distance contribution lies between zero and $4t^2$. Choose t so the original positive comparisons have squared gaps at least $8t^2$. Every strict comparison then retains a squared gap of at least $4t^2$, independently of k.
4. **SquareBall, PairLoss, GraphLimit.** An action contracts every real vector in Euclidean norm. The best payoff b on the common block exists by compactness. Every action restricts to a contraction there and has diagonal entries of magnitude at most one. A block action achieves the common optimum with the appropriate signed identity on the tail when the world is known. For a common action the two tail contributions cancel. Setting the tail action to zero attains the guarantee simultaneously. The resulting exact minimax relative loss is
$$ \frac{2ta\sqrt{k}}{b+2ta\sqrt{k}}\longrightarrow 1 . $$
Here b is represented by a maximized Frobenius pairing with a contraction, the dual definition of nuclear norm. The proof does not assume a polar implementation or an SVD routine.

### Interface to a strict neighborhood graph

Use any witnessing distance array d for the desired strict graph, and take W to be its prescribed averaging matrix. Every retained versus omitted comparison is strict and therefore persists in both families. The statement proves these comparisons for all triples directly. It does not execute a sorting algorithm or certify behavior when the cutoff is tied. The helper lemmas energy_entries, energy_bounds, fixed_radius and ordinary_gap in GraphReadout.lean convert the squared margin to an ordinary margin. In particular each report has squared norm $R=n+t^2$, each squared distance is at most $4R$, and the ordinary gap is at least $t^2/\sqrt R$. This last substitution is recorded here separately from the main declaration. The limit fixes the input graph and gives no uniform rate across graphs.

The reflection in gram_fiber concerns a separate observation model. That argument alone does not preserve individual spectra.

## Theorem 10

Start with NNM.conditional_value in ConditionalValue.lean. The statement works for a finite list of reports, a fixed real mixing matrix W, arbitrary target weights w and a finite-dimensional real inner product space E. The Lean index n is the manuscript row count p. Rows n E is the Euclidean direct sum of n copies of E. Its norm is Frobenius. The theorem assumes n > 0, unit norm for the original target and at least n dimensions outside the span of all rows of all mixed reports. The generic gram_game in PairGame.lean is an earlier conditional formulation.

1. Game.lean invokes Mathlib's Sion theorem on a compact convex hull and compact convex action set. With a support function N, game_value identifies the value by a minimizer of N. It extends the guarantee back to the original set, without assuming that set is convex.
2. Weights.lean proves reweight in both directions with a positive normalization and a finite probability law. Ratio.lean combines this change of measure with the minimax theorem. The assumptions of minimax_ratio on all finite laws are discharged inside gram_game.
3. Tangent.lean proves a supporting bound using Cauchy--Schwarz, action symmetry, squared radius and duality. The proof uses a different route from the manuscript's trace Jensen argument. For a positive level tau, set b_i=max(d_i/tau-1,0). With B the negative aligned matrix with singular values b_i, fill_tangent gives p+2N(B)+||B||_F^2=1/tau^2 and 1/tau+<B,D>=F(D). Applying the bound to each unit observation and averaging gives moment_fill.
4. When the mean has norm one, a rank-deficient mean may have no positive fill level. unit_law covers that boundary. A probability average of unit vectors can have norm one only if all positive-mass atoms equal the mean. Then N(D)=F(D) suffices. No inversion of a zero fill level is needed.
5. gram_pair derives the two compatible observations for an orthogonal perturbation with the required squared norm and zero measured components.

### Concrete proof and interpretation

- RowModel and ActionBall define actions by contraction of the transpose on all real coefficient vectors. The support value reward is attained. RotateRows and Diagonal diagonalize the Gram operator of the rows. In Water, value_lengths identifies reward with the sum of the resulting row lengths, i.e. the singular values. AlignRows and Water construct a valid fill level, using zero at the boundary. The definition selects one admissible level. The statement does not quantify over other choices of level or identify a separate SVD implementation.
- FiberCompact proves continuity of reward and compactness after normalization. HullCompact uses Carathéodory and a finite union of compact images of products of probability simplices and target sets. These facts discharge the last topological hypothesis of full_domain.
- Mirror and SymGame symmetrize a normalized minimizer using reflection in the mixed row span. Average bounds the expected support value after reweighting. Unused, Water and CapPair construct the two completions. Concrete proves optimality among candidates with rows in the mixed row span.
- WaterSupport proves an affine upper bound on the filled sum throughout the unit ball. ProjectWater applies it with a supporting matrix and its reflection to show that projection preserves measurements, decreases reward weakly and increases the filled sum weakly. FullDomain therefore compares the optimizing D with every feasible Y, including those with rows outside the mixed row span.
- The chosen action guarantees at least reward(D)/water(D) on every compatible mean. Every action has average relative payoff at most that ratio under equal weights on D+Z and D-Z. Both means belong to the actual Gram fiber and have the same positive denominator. The two atoms may coincide. Together these inequalities certify the minimax reward, which equals one minus the manuscript loss.

This result concerns exact real arithmetic and the Gram interface. It does not check the numerical search, recomputation of neighbors from distances, the additional spectral constraints, or every intermediate statement of the manuscript proof.

## Proposition 11

- TraceBound.lean proves the rearrangement inequality by decomposing decreasing sequences into prefixes and bounding rectangle sums by row and column budgets. SingularFrame.lean proves the Bessel bounds and the von Neumann inequality for two supplied real singular frames. The input sequences are decreasing on the natural numbers, zero at n, and only the first n entries are used.
- Tests.lean derives the residual penalty directly from the residual Gram data. Expand each test row orthogonal to the observed span in unit directions e_k, with coefficients c_ki. Cauchy--Schwarz bounds each term by the square root of c_k^T G_res c_k. Summing gives the checked penalty. For an orthonormal basis of right singular directions of the weighted test matrix, completed through its null space, these norms are exactly the singular values, including zeros. This last identification is analytic.
- Bridge.lean combines the test-row expansion, linear spectral tests, affine majorant, residual penalty and division by the action scale in spectral_bridge. The proof obtains the numerical payoff bound, conditional on frame decompositions, the inner product factorization for rank-one products, a support-function model, norm bounds, and an expansion of the projected test rows. outer_dot checks the corresponding finite-coordinate product identity.

### Matrix specialization

The final entry is **concrete_spectral** in ConcreteSpectral.lean. Its variables P and R are the projected and residual reports, respectively. The manuscript uses R for the residual Gram matrix. The input V is a reference realization with that Gram. The subspace S contains the measured directions in the flattened report space. Each actual residual row is orthogonal to S. The theorem assumes the supplied spectra d of the linear report tests are correct and the target has unit Frobenius norm.

1. OrderedTurn diagonalizes the left Gram operator with its eigenvalues in decreasing order. OrderedSeries reconstructs each matrix, allowing zero normalized rows at zero singular values. WeakFrame handles these zeros in the Bessel and trace arguments. Thus row_trace needs only its two matrix arguments.
2. NuclearPenalty rotates the residuals and tests by a common orthogonal matrix. CertificateRows proves that the same rotation and lengths work for any residual realization with the reference Gram. Pairing against the negative row polar gives a nuclear lower bound for the unobserved term.
3. GramPenalty gives an explicit factor L with $L^\top L=G_{\rm res}$. The penalty is the support value of $LJ(I-\mathcal P)$ over contractions, the dual definition of nuclear norm. The manuscript uses the symmetric square root in place of L. Both products have identical column Grams by multiplication. This last identification with the symmetric-root convention is an analytic interpretation. No matrix square-root routine is assumed to be exact.
4. The action scale may be any positive number bounding all singular lengths of $D+tB$. The declaration proves feasibility of the scaled action and a pointwise relative payoff guarantee for every compatible residual. The usual choice is the maximum of one and the largest length. The bound uses $K=\sqrt{p+2N(B)+\|B\|_F^2}$. There is no unused-width condition.

The proof does not reconstruct a reference realization from raw measurements, certify a PSD completion, validate solver outputs or bound floating-point error. The input equalities must hold in exact arithmetic. Supplying the same observation data to all compatible worlds and translating the uniform payoff into a loss bound is the manuscript interpretation.

