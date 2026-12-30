import Paper.FairAuxiliary
import Paper.SmoothingMixture

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {m T : ℕ} {β : ℝ} {r : Fin (m + 1) → MaskLaw T}

def residualWithMarkedFair (i : Fin (m + 1)) (u : Fin m → ResidualRow T) :
    Fin (m + 1) → ResidualRow T :=
  i.insertNth (α := fun _ => ResidualRow T) (fun _ => none) u

@[simp] theorem residualWithMarkedFair_same (i : Fin (m + 1)) (u : Fin m → ResidualRow T) :
    residualWithMarkedFair i u i = fun _ => none := by
  simp [residualWithMarkedFair]

@[simp] theorem residualWithMarkedFair_succAbove (i : Fin (m + 1)) (u : Fin m → ResidualRow T)
    (j : Fin m) : residualWithMarkedFair i u (i.succAbove j) = u j := by
  simp [residualWithMarkedFair]

noncomputable def residualLatentWeight (i : Fin (m + 1))
    (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β) (u : Fin m → ResidualRow T) : ℝ :=
  ∏ j, (aux j).weight (u j)

theorem residualLatentWeight_nonneg (i : Fin (m + 1))
    (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β) (u : Fin m → ResidualRow T) :
    0 ≤ residualLatentWeight i aux u :=
  Finset.prod_nonneg fun j _ => (aux j).nonneg (u j)

theorem residualLatentWeight_sum (i : Fin (m + 1))
    (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β) :
    ∑ u, residualLatentWeight i aux u = 1 := by
  unfold residualLatentWeight
  rw [← Fintype.prod_sum (fun (j : Fin m) (v : ResidualRow T) => (aux j).weight v)]
  simp only [(aux _).normalized, Finset.prod_const_one]

noncomputable def markedCompletionWeight (q : MaskLaw T) (i : Fin (m + 1))
    (u : Fin m → ResidualRow T) (v : Matrix (m + 1) T) : ℝ :=
  (∏ j, completionRowMass (residualWithMarkedFair i u j) (v j)) * q.density (v i)

theorem markedCompletionWeight_explicit (q : MaskLaw T) (i : Fin (m + 1))
    (u : Fin m → ResidualRow T) (v : Matrix (m + 1) T) :
    markedCompletionWeight q i u v =
      q.weight (v i) * ∏ j, completionRowMass (u j) (v (i.succAbove j)) := by
  unfold markedCompletionWeight
  rw [Fin.prod_univ_succAbove _ i]
  simp only [residualWithMarkedFair_same, residualWithMarkedFair_succAbove]
  have hh : completionRowMass (fun _ : Fin T => none) (v i) = (uniformMask T).weight (v i) := by
    simp [completionRowMass, completionBitMass, uniformMask]
  rw [hh]
  have hC : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  unfold uniformMask MaskLaw.density
  simp only
  field_simp

theorem markedCompletionWeight_nonneg (q : MaskLaw T) (i : Fin (m + 1))
    (u : Fin m → ResidualRow T) (v : Matrix (m + 1) T) :
    0 ≤ markedCompletionWeight q i u v := by
  rw [markedCompletionWeight_explicit]
  exact mul_nonneg (q.nonneg _) (Finset.prod_nonneg fun j _ =>
    Finset.prod_nonneg fun t _ => completionBitMass_nonneg (u j t) (v (i.succAbove j) t))

theorem markedCompletionWeight_sum (q : MaskLaw T) (i : Fin (m + 1))
    (u : Fin m → ResidualRow T) : ∑ v, markedCompletionWeight q i u v = 1 := by
  classical
  let f (j : Fin (m + 1)) (z : Row T) := if j = i then q.weight z
    else completionRowMass (residualWithMarkedFair i u j) z
  have hfactor (v : Matrix (m + 1) T) : markedCompletionWeight q i u v = ∏ j, f j (v j) := by
    rw [markedCompletionWeight_explicit, Fin.prod_univ_succAbove _ i]
    simp [f]
  simp only [hfactor]
  rw [← Fintype.prod_sum f]
  have hnorm (j : Fin (m + 1)) : ∑ z, f j z = 1 := by
    by_cases hji : j = i <;> simp [f, hji, q.mass, completionRowMass_sum]
  simp only [hnorm, Finset.prod_const_one]

private theorem residual_mixture_weight (q : MaskLaw T) (i : Fin (m + 1))
    (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β) (v : Matrix (m + 1) T) :
    ∑ u, residualLatentWeight i aux u * markedCompletionWeight q i u v =
      ∏ j, ((Function.update r i q) j).weight (v j) := by
  classical
  calc
    _ = ∑ u : Fin m → ResidualRow T, q.weight (v i) *
        ∏ j, (aux j).weight (u j) * completionRowMass (u j) (v (i.succAbove j)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [markedCompletionWeight_explicit, Finset.prod_mul_distrib]
      unfold residualLatentWeight
      ring
    _ = q.weight (v i) * ∏ j, (r (i.succAbove j)).weight (v (i.succAbove j)) := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin m) (a : ResidualRow T) =>
        (aux j).weight a * completionRowMass a (v (i.succAbove j)))]
      simp only [(aux _).recovers]
    _ = _ := by
      rw [Fin.prod_univ_succAbove _ i]
      simp

/-- Conditioning on residual branches and then tilting the marked fair row
recovers the original independent-user transcript law with that row updated. -/
theorem independentMaskTranscriptMass_eq_residual_mixture (q : MaskLaw T) (i : Fin (m + 1))
    (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β) (a : FeedbackRule (m + 1) T) :
    independentMaskTranscriptMass (Function.update r i q) a =
      fun k => ∑ u, residualLatentWeight i aux u *
        pushMass (transcript a) (markedCompletionWeight q i u) k := by
  classical
  funext k
  unfold independentMaskTranscriptMass pushMass
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hk : transcript a v = k
  · simpa only [hk, ite_true] using (residual_mixture_weight q i aux v).symm
  · simp [hk]

theorem residualLatentWeight_count_binomial (i : Fin (m + 1))
    (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β) (t : Fin T) (k : Fin (m + 1)) :
    ∑ u : Fin m → ResidualRow T,
      (if ScalarRisk.bitCount (fun j => decide (u j t = none)) = k then residualLatentWeight i aux u else 0) =
        ScalarRisk.binomialCountMass m β k.val := by
  apply independentFlags_countMass (fun j => (aux j).weight) (fun j => (aux j).normalized)
    (fun _ a => decide (a t = none)) β _ k
  intro j
  simpa only [decide_eq_true_eq] using (aux j).marginal t

theorem residualWithMarkedFair_count (i : Fin (m + 1)) (u : Fin m → ResidualRow T) (t : Fin T) :
    (Finset.univ.filter fun j => residualWithMarkedFair i u j t = none).card =
      1 + (ScalarRisk.bitCount (fun j => decide (u j t = none))).val := by
  have hs {a : ℕ} (f : Fin a → Prop) [DecidablePred f] :
      (Finset.univ.filter f).card = ∑ j, if f j then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  change (Finset.univ.filter fun j => residualWithMarkedFair i u j t = none).card =
    1 + ((Finset.univ : Finset (Fin m)).filter fun j => decide (u j t = none) = true).card
  rw [hs, hs, Fin.sum_univ_succAbove _ i]
  simp only [residualWithMarkedFair_same, residualWithMarkedFair_succAbove, ite_true, decide_eq_true_eq]

/-- Apply the finite latent bound to any checked fixed-residual comparison. -/
theorem independentMaskTranscriptMass_one_row_of_fixedResidual (q p : MaskLaw T)
    (i : Fin (m + 1)) (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β)
    (a : FeedbackRule (m + 1) T)
    (hlocal : ∀ u : Fin m → ResidualRow T,
      TV (pushMass (transcript a) (markedCompletionWeight q i u))
        (pushMass (transcript a) (markedCompletionWeight p i u)) ≤
        Real.sqrt (latentWalshEnergy q p
          (fun t => ScalarRisk.bitCount (fun j => decide (u j t = none)))) / 2) :
    TV (independentMaskTranscriptMass (Function.update r i q) a)
      (independentMaskTranscriptMass (Function.update r i p) a) ≤
      Real.sqrt (smoothingEnergy (m + 1) β q p) / 2 := by
  rw [independentMaskTranscriptMass_eq_residual_mixture q i aux a,
    independentMaskTranscriptMass_eq_residual_mixture p i aux a]
  exact TV_latent_binomial_smoothing q p β (residualLatentWeight i aux)
    (residualLatentWeight_nonneg i aux) (residualLatentWeight_sum i aux)
    (fun u t => ScalarRisk.bitCount (fun j => decide (u j t = none))) _ _
    (residualLatentWeight_count_binomial i aux) hlocal

end Paper
