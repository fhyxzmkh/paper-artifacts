import Paper.Table1Alias
import Paper.LatticeConvolutionPower

open scoped BigOperators
open Finset

set_option autoImplicit false

namespace Paper

variable {N : ℕ} [NeZero N]

/-- Independently sampled residues have the iterated cyclic convolution law. -/
theorem cyclicConvolutionPower_expectation (p : ZMod N → ℝ) (m : ℕ) (g : ZMod N → ℝ) :
    (∑ x : Fin m → ZMod N, (∏ i, p (x i)) * g (∑ i, x i)) =
      ∑ z, cyclicConvolutionPower p m z * g z := by
  classical
  induction m generalizing g with
  | zero =>
    simp [cyclicConvolutionPower, cyclicPointMass, ite_mul]
  | succ m ih =>
    let e : ((Fin m → ZMod N) × ZMod N) ≃ (Fin (m+1) → ZMod N) :=
      { toFun := fun x => Fin.cons x.2 x.1
        invFun := fun x => (fun i => x i.succ, x 0)
        left_inv := by intro x; simp
        right_inv := by
          intro x
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let h (j : ZMod N) := ∑ k, p k * g (j+k)
    calc
      _ = ∑ x : (Fin m → ZMod N) × ZMod N,
          ((∏ i, p (x.1 i)) * p x.2) * g ((∑ i, x.1 i)+x.2) := by
        symm
        refine Fintype.sum_equiv e _ _ fun x => ?_
        simp [e, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_comm, add_comm]
      _ = ∑ x : Fin m → ZMod N, (∏ i, p (x i)) * h (∑ i, x i) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro x _
        unfold h
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = ∑ j, cyclicConvolutionPower p m j * h j := ih h
      _ = _ := by
        simp only [h, cyclicConvolutionPower, cyclicConvolution, sum_mul, mul_sum]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro j _
        refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun k => ?_
        change cyclicConvolutionPower p m j * (p k * g (j+k)) =
          (cyclicConvolutionPower p m j * p (j+k-j)) * g (j+k)
        rw [show j+k-j=k by ring, mul_assoc]

theorem cyclicDifference_fiber (p : ZMod N → ℝ) (z : ZMod N) :
    (∑ x : ZMod N × ZMod N, if x.1-x.2 = z then p x.1 * p x.2 else 0) =
      cyclicConvolution p (fun t => p (-t)) z := by
  classical
  rw [Fintype.sum_prod_type, cyclicConvolution]
  apply sum_congr rfl
  intro j _
  have h (k : ZMod N) : j-k=z ↔ k=j-z := by
    constructor
    · intro he
      calc
        k = j-(j-k) := by ring
        _ = j-z := by rw [he]
    · rintro rfl
      ring
  simp [h, neg_sub]

variable {a b P Q : ℕ} [NeZero P] [NeZero Q]

noncomputable def table1CyclicRowWeight (e : ZMod N ≃+ Table1Period P Q)
    (p : Table1BlockCounts a b → ℝ) (z : ZMod N) : ℝ :=
  table1PeriodicRowWeight P Q p (e z)

noncomputable def table1CyclicPairWeight (e : ZMod N ≃+ Table1Period P Q)
    (p : Table1BlockCounts a b → ℝ) : ZMod N → ℝ :=
  cyclicConvolution (table1CyclicRowWeight e p) (fun z => table1CyclicRowWeight e p (-z))

/-- Pulling back the folded row law along the additive CRT map yields cyclic
convolution of the row law with its reflection, iterated for the iid pairs. -/
theorem table1_periodic_expect_eq_cyclic (e : ZMod N ≃+ Table1Period P Q)
    (p : Table1BlockCounts a b → ℝ) (m : ℕ) (g : Table1Period P Q → ℝ) :
    table1Expect m p (fun z => g (table1ResidueMap P Q z)) =
      ∑ z, cyclicConvolutionPower (table1CyclicPairWeight e p) m z * g (e z) := by
  classical
  let E := Equiv.piCongrRight (fun _ : Fin m => e.toEquiv.prodCongr e.toEquiv)
  let ρ := table1CyclicRowWeight e p
  let F (x : Fin m → ZMod N) := g (e (∑ i, x i))
  calc
    _ = ∑ x : Fin m → Table1Period P Q × Table1Period P Q,
          (∏ i, table1PeriodicRowWeight P Q p (x i).1 *
            table1PeriodicRowWeight P Q p (x i).2) * g (∑ i, ((x i).1-(x i).2)) :=
      table1_periodic_expect_eq_iid_rows p m g
    _ = ∑ x : Fin m → ZMod N × ZMod N,
          (∏ i, ρ (x i).1 * ρ (x i).2) * F (fun i => (x i).1-(x i).2) := by
      symm
      refine Fintype.sum_equiv E _ _ fun x => ?_
      simp [E, ρ, table1CyclicRowWeight, F, map_sum, map_sub]
    _ = _ := by
      rw [table1_iid_sum_push (fun x : ZMod N × ZMod N => ρ x.1 * ρ x.2)
        (fun x => x.1-x.2) F]
      simp_rw [cyclicDifference_fiber]
      exact cyclicConvolutionPower_expectation _ m (fun z => g (e z))

theorem table1_periodicAccuracy_eq_cyclic (e : ZMod N ≃+ Table1Period P Q)
    (p : Table1BlockCounts a b → ℝ) (m : ℕ) :
    table1PeriodicAccuracy P Q m p =
      1/2 + |(∑ z, cyclicConvolutionPower (table1CyclicPairWeight e p) m z *
        table1PeriodicScore (e z)) - 1/2| := by
  rw [table1PeriodicAccuracy, table1_periodic_expect_eq_cyclic e p m table1PeriodicScore]

/-- The certified cyclic expectation is within the two Chernoff tails
of the original equal-prior test accuracy. -/
theorem table1_originalAccuracy_near_cyclic (e : ZMod N ≃+ Table1Period P Q)
    {T : ℕ} (q : MaskLaw T) (f : Fin (T+1) → ℝ)
    (hf : ∀ u, q.density u = f (layerIndex u)) (m H : ℕ)
    {V W : Finset (Fin T)} (hd : Disjoint V W) (hc : V ∪ W = univ)
    (hP : 2*H ≤ P) (hQ : 2*H ≤ Q) {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    let row := table1BlockWeight T V.card W.card f
    let p := releaseMass q.channel (blockPopulationA m T)
    let p' := releaseMass q.channel (blockPopulationB m W)
    let test := halfCubeTieRandomizedTest V W
    |max (equalPriorAccuracy p p' test) (equalPriorAccuracy p' p test) -
        (1/2 + |(∑ z, cyclicConvolutionPower (table1CyclicPairWeight e row) m z *
          table1PeriodicScore (e z)) - 1/2|)| ≤
      table1ChernoffBound row (fun z => z.1.val) r₁ m H +
      table1ChernoffBound row (fun z => z.2.val) r₂ m H := by
  dsimp only
  rw [table1_originalAccuracy_eq q f hf m hd hc,
    ← table1_periodicAccuracy_eq_cyclic e (table1BlockWeight T V.card W.card f) m]
  exact table1_periodicAccuracy_error _ (table1BlockWeight_nonneg q f hf hd hc) m H hP hQ hr₁ hr₂

end Paper
