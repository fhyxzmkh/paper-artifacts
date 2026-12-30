import Paper.ApproxPrivacy
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.Compact

open scoped BigOperators

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

/-- The exact event-excess curve for T identical randomized responses. -/
noncomputable def privacyCurve (T : ℕ) (ε m : ℝ) : ℝ :=
  let p := truthProb m
  let q := 1 - p
  ∑ i ∈ Finset.range (T + 1), (T.choose i : ℝ) *
    max 0 (p ^ i * q ^ (T - i) - Real.exp ε * (q ^ i * p ^ (T - i)))

private def rowToSet (T : ℕ) : Row T ≃ Finset (Fin T) where
  toFun y := Finset.univ.filter fun t => y t = true
  invFun s t := decide (t ∈ s)
  left_inv y := by
    funext t
    cases hy : y t <;> simp [hy]
  right_inv s := by
    ext t
    simp

private theorem sum_rowToSet_card (T : ℕ) (f : ℕ → ℝ) :
    (∑ y : Row T, f ((rowToSet T) y).card) =
      ∑ i ∈ Finset.range (T + 1), (T.choose i : ℝ) * f i := by
  classical
  rw [(rowToSet T).sum_comp (fun s => f s.card)]
  have hm (s : Finset (Fin T)) (_ : s ∈ Finset.univ) : s.card ∈ Finset.range (T + 1) := by
    simpa using Nat.lt_succ_of_le (s.card_le_univ)
  rw [← Finset.sum_fiberwise_of_maps_to' hm f]
  apply Finset.sum_congr rfl
  intro i _
  have hf : (Finset.univ.filter (fun s : Finset (Fin T) => s.card = i)) =
      (Finset.univ : Finset (Fin T)).powersetCard i := by
    ext s
    simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  simp

private theorem prod_rowToSet_card (y : Row T) (p q : ℝ) :
    (∏ t, if y t = true then p else q) =
      p ^ ((rowToSet T) y).card * q ^ (T - ((rowToSet T) y).card) := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  let s := (rowToSet T) y
  have hcomp : (Finset.univ.filter (fun t => ¬ y t = true)) = sᶜ := by
    ext t
    simp [s, rowToSet]
  change p ^ s.card * q ^ (Finset.univ.filter (fun t => ¬ y t = true)).card = _
  rw [hcomp, Finset.card_compl]
  simp [s]

private theorem uniformProduct_weight_true {Q : Channel T} {m : ℝ}
    (hInd : IndependentResponse Q (fun _ => m)) (y : Row T) :
    Q.weight (fun _ => true) y = truthProb m ^ ((rowToSet T) y).card *
      (1 - truthProb m) ^ (T - ((rowToSet T) y).card) := by
  rw [hInd]
  simp only [ExactHiding.bit, eq_comm (a := true)]
  exact prod_rowToSet_card y _ _

private theorem uniformProduct_weight_false {Q : Channel T} {m : ℝ}
    (hInd : IndependentResponse Q (fun _ => m)) (y : Row T) :
    Q.weight (fun _ => false) y = (1 - truthProb m) ^ ((rowToSet T) y).card *
      truthProb m ^ (T - ((rowToSet T) y).card) := by
  rw [hInd, ← prod_rowToSet_card]
  apply Finset.prod_congr rfl
  intro t _
  cases h : y t <;> simp [ExactHiding.bit, h]

theorem IndependentResponse.eventExcess_eq_privacyCurve {Q : Channel T} {m : ℝ}
    (hInd : IndependentResponse Q (fun _ => m)) (ε : ℝ) :
    eventExcess (Real.exp ε) (Q.weight (fun _ => true)) (Q.weight (fun _ => false)) =
      privacyCurve T ε m := by
  unfold eventExcess privacyCurve
  simp only [uniformProduct_weight_true hInd, uniformProduct_weight_false hInd]
  exact sum_rowToSet_card T (fun i =>
    max 0 (truthProb m ^ i * (1 - truthProb m) ^ (T - i) -
      Real.exp ε * ((1 - truthProb m) ^ i * truthProb m ^ (T - i))))

theorem IndependentResponse.approxLDP_iff_privacyCurve {Q : Channel T} {m : ℝ}
    (hInd : IndependentResponse Q (fun _ => m)) (hm : 0 ≤ m ∧ m ≤ 1) (ε δ : ℝ) :
    ApproxLDP Q ε δ ↔ privacyCurve T ε m ≤ δ := by
  rw [hInd.approxLDP_iff_opposite (fun _ => hm), hInd.eventExcess_eq_privacyCurve]

theorem continuous_privacyCurve (T : ℕ) (ε : ℝ) : Continuous (privacyCurve T ε) := by
  unfold privacyCurve truthProb
  fun_prop

theorem privacyCurve_zero (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : privacyCurve T ε 0 = 0 := by
  have hR := Real.one_le_exp hε
  have hf (i : ℕ) :
      max 0 ((1 / 2 : ℝ) ^ i * (1 / 2) ^ (T - i) -
        Real.exp ε * ((1 / 2) ^ i * (1 / 2) ^ (T - i))) = 0 :=
    max_eq_left (sub_nonpos.mpr (le_mul_of_one_le_left (by positivity) hR))
  have hp : truthProb (0 : ℝ) = 1 / 2 := by norm_num [truthProb]
  have hq : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [privacyCurve, hp, hq, hf, mul_zero, Finset.sum_const_zero]

theorem privacyCurve_one {T : ℕ} (hT : 0 < T) (ε : ℝ) : privacyCurve T ε 1 = 1 := by
  have hp : truthProb (1 : ℝ) = 1 := by norm_num [truthProb]
  rw [privacyCurve]
  simp only [hp, sub_self, one_pow, one_mul, mul_one]
  rw [Finset.sum_eq_single T]
  · simp [Nat.ne_of_gt hT]
  · intro i hi hne
    have hi' : i ≤ T := by simpa using hi
    have hlt : 0 < T - i := Nat.sub_pos_of_lt (lt_of_le_of_ne hi' hne)
    have hnon : 0 ≤ Real.exp ε * (0 : ℝ) ^ i := by positivity
    simp [Nat.ne_of_gt hlt, hnon]
  · simp

/-- Maximum feasible common gain for event-form approximate local privacy. -/
noncomputable def approxOptimalGain (T : ℕ) (ε δ : ℝ) : ℝ :=
  sSup {m : ℝ | m ∈ Set.Icc 0 1 ∧ privacyCurve T ε m ≤ δ}

theorem approxOptimalGain_isGreatest {T : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsGreatest {m : ℝ | m ∈ Set.Icc 0 1 ∧ privacyCurve T ε m ≤ δ}
      (approxOptimalGain T ε δ) := by
  let s := {m : ℝ | m ∈ Set.Icc 0 1 ∧ privacyCurve T ε m ≤ δ}
  have hc : IsCompact s :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage (continuous_privacyCurve T ε))
  have hs : s.Nonempty := ⟨0, ⟨by simp, by simpa [privacyCurve_zero T hε] using hδ⟩⟩
  exact ⟨hc.sSup_mem hs, fun _ hm => le_csSup hc.bddAbove hm⟩

theorem approxOptimalGain_bounds {T : ℕ} {ε δ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    0 < approxOptimalGain T ε δ ∧ approxOptimalGain T ε δ < 1 := by
  have hGreat := approxOptimalGain_isGreatest (T := T) hε.le hδ
  have he := equalGain_bounds hε hT
  have hInd : IndependentResponse (equalGainMask hε hT).channel (fun _ => equalGain ε T) :=
    productMask_independentResponse _ _
  have hPriv := (equalGainMask_exact_private (n := 2) hε hT).1
  have hApproxZero := (pureLDP_iff_approxLDP_zero _ _).mp hPriv
  have hCurve := (hInd.approxLDP_iff_privacyCurve ⟨he.1.le, he.2.le⟩ ε 0).mp hApproxZero
  refine ⟨he.1.trans_le (hGreat.2 ⟨⟨he.1.le, he.2.le⟩, hCurve.trans hδ⟩),
    lt_of_le_of_ne hGreat.1.1.2 ?_⟩
  intro h
  have hd := hGreat.1.2
  change privacyCurve T ε (approxOptimalGain T ε δ) ≤ δ at hd
  rw [h, privacyCurve_one hT] at hd
  linarith

theorem privacyCurve_monotoneOn (T : ℕ) (ε : ℝ) :
    MonotoneOn (privacyCurve T ε) (Set.Icc 0 1) := by
  intro a ha b hb hab
  by_cases hz : b = 0
  · have hEq : a = b := le_antisymm hab (by rw [hz]; exact ha.1)
    rw [hEq]
  · have hPos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hz)
    let A := (productMask (T := T) (fun _ => a) (fun _ => ha)).channel
    let B := (productMask (T := T) (fun _ => b) (fun _ => hb)).channel
    have hA : IndependentResponse A (fun _ => a) := productMask_independentResponse _ _
    have hB : IndependentResponse B (fun _ => b) := productMask_independentResponse _ _
    have hPriv : ApproxLDP B ε (privacyCurve T ε b) :=
      (hB.approxLDP_iff_privacyCurve hb ε _).mpr le_rfl
    exact (hA.approxLDP_iff_privacyCurve ha ε _).mp
      (hB.approxLDP_lowerGain hA hPriv (fun _ => hPos) (fun _ => ⟨ha.1, hab⟩))

noncomputable def approxOptimalMask {T : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    MaskLaw T :=
  productMask (fun _ => approxOptimalGain T ε δ)
    (fun _ => (approxOptimalGain_isGreatest (T := T) hε hδ).1.1)

theorem approxOptimalMask_independentResponse {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IndependentResponse (approxOptimalMask (T := T) hε hδ).channel
      (fun _ => approxOptimalGain T ε δ) :=
  productMask_independentResponse _ _

theorem approxOptimalMask_calibrated {ε δ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    Calibrated (approxOptimalMask (T := T) hε.le hδ).channel (fun _ => approxOptimalGain T ε δ) :=
  productMask_calibrated _ _ (fun _ => (approxOptimalGain_bounds hT hε hδ hδ').1)

theorem approxOptimalMask_exact_private {n : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ApproxLDP (approxOptimalMask (T := T) hε hδ).channel ε δ ∧
      D (approxOptimalMask (T := T) hε hδ).channel n = 0 := by
  have hGreat := approxOptimalGain_isGreatest (T := T) hε hδ
  have hInd := approxOptimalMask_independentResponse (T := T) hε hδ
  exact ⟨(hInd.approxLDP_iff_privacyCurve hGreat.1.1 ε δ).mpr hGreat.1.2,
    D_eq_zero_of_independentResponse hInd⟩

theorem approxOptimalGain_lt_of_privacyCurve_gt {ε δ u : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hu : u ∈ Set.Icc 0 1) (h : δ < privacyCurve T ε u) :
    approxOptimalGain T ε δ < u := by
  have hGreat := approxOptimalGain_isGreatest (T := T) hε hδ
  by_contra! hn
  have hmono := privacyCurve_monotoneOn T ε hu hGreat.1.1 hn
  linarith [hGreat.1.2]

end Paper
