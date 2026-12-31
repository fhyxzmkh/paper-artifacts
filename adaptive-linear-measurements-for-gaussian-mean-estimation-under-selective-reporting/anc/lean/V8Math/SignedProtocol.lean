import V8Math.CapConstants

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

/-- Contrast used in the two-batch capped comparison, in manuscript order. -/
def signedContrast4 : Fin 4 → ℝ := ![√(0.497:ℝ), -√(0.497:ℝ), √(0.003:ℝ), -√(0.003:ℝ)]

def signedTotal2 : Fin 4 → ℝ := ![√((1:ℝ)/2), √((1:ℝ)/2), 0, 0]

theorem signedContrast4_sum : (∑ i, signedContrast4 i) = 0 := by
  simp [signedContrast4,Fin.sum_univ_succ]

theorem signedContrast4_unit : (∑ i, signedContrast4 i ^ 2) = 1 := by
  simp only [signedContrast4,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_unique,Finset.sum_singleton,neg_sq]
  norm_num only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.497),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.003)]
  norm_num [div_pow,Real.sq_sqrt]

theorem signedTotal2_unit : (∑ i, signedTotal2 i ^ 2) = 1 := by
  norm_num [signedTotal2,Fin.sum_univ_succ,Real.sq_sqrt]

theorem signedContrast4_perp : ∑ i, signedContrast4 i * signedTotal2 i = 0 := by
  simp [signedContrast4,signedTotal2,Fin.sum_univ_succ]

/-- Adaptive weight evaluated after the contrast is observed. -/
def signedWeight (d p x : ℝ) :=
  capBiasUnit * √d * (1 - (1/√(1-p))*Real.exp (-p*x^2/(2*(1-p))))

theorem signedWeight_meas (d p : ℝ) : Measurable (signedWeight d p) := by
  unfold signedWeight
  fun_prop

theorem signedWeight_bound {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (x : ℝ) :
    |signedWeight d p x| ≤ capBiasUnit*√d := by
  obtain ⟨hp0,hp1⟩ := hp
  have hc : 0 ≤ capBiasUnit*√d := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have hs : (1:ℝ)/2 ≤ √(1-p) := Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < √(1-p) := lt_of_lt_of_le (by norm_num) hs
  have hdiv : (1:ℝ)/√(1-p) ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  have hdiv0 : 0 ≤ (1:ℝ)/√(1-p) := by positivity
  have he : Real.exp (-p*x^2/(2*(1-p))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hp0 (sq_nonneg x)]) (by linarith))
  have hmul := mul_le_of_le_one_right hdiv0 he
  have hmul0 : 0 ≤ (1/√(1-p))*Real.exp (-p*x^2/(2*(1-p))) := by positivity
  rw [signedWeight,abs_mul,abs_of_nonneg hc]
  refine mul_le_of_le_one_right hc (abs_le.mpr ⟨?_,?_⟩)
  · linarith
  · linarith

theorem signed_weighted_leverage {J : Type} [Fintype J] (D : J → ℝ) (j : J)
    (hs : 213 ≤ ∑ i, signedWeight 2 0.497 (D i) ^ 2) :
    0.497 + signedWeight 2 0.497 (D j)^2/(2*∑ i, signedWeight 2 0.497 (D i)^2) <
      (1:ℝ)/2 := by
  have hj := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _))).mpr
    (signedWeight_bound (d := 2) (p := 0.497) (by constructor <;> norm_num) (D j))
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show capBiasUnit^2 = 2/π by unfold capBiasUnit; exact Real.sq_sqrt (by positivity)] at hj
  have hu : signedWeight 2 0.497 (D j)^2/(2*∑ i, signedWeight 2 0.497 (D i)^2) ≤ 2/(213*π) := by
    apply (div_le_iff₀ (by linarith : 0 < 2*∑ i, signedWeight 2 0.497 (D i)^2)).mpr
    have hπ : 0 < 2/(213*π) := by positivity
    calc
      _ ≤ 2/π*2 := hj
      _ = 2/(213*π)*(2*213) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hπ.le
  have hnum : (2:ℝ)/(213*π) < 0.003 := by
    rw [div_lt_iff₀ (by positivity : 0 < 213*π)]
    linarith only [Real.pi_gt_d20]
  linarith only [hu,hnum]

theorem signed_cap_with_zero {J I : Type} [Fintype J] [Fintype I] {B : J → I → ℝ}
    (hB : HalfCap B) : HalfCap (fun j : Option J => j.elim (0 : I → ℝ) B) := by
  intro w i
  have he (r : I) : rowMix (fun j : Option J => j.elim (0 : I → ℝ) B) w r = rowMix B (fun j => w (some j)) r := by
    simp [rowMix,Fintype.sum_option]
  simp_rw [he]
  exact hB _ _

theorem signed_cap_scale {J I : Type} [Fintype J] [Fintype I] {B : J → I → ℝ}
    (hB : HalfCap B) (c : J → ℝ) : HalfCap (fun j i => c j * B j i) := by
  intro w i
  simpa only [rowMix,mul_assoc] using hB (fun j => w j*c j) i

theorem signed_cap_append_ortho {J I : Type} [Fintype J] [Fintype I] {B : J → I → ℝ}
    (ho : OrthoRows B) {w : I → ℝ} (hw : ∑ i, w i^2 = 1)
    (hp : ∀ j, ∑ i, B j i*w i = 0)
    (hl : ∀ i, leverage B i + w i^2 ≤ 1/2) : HalfCap (fun j : Option J => j.elim w B) := by
  have hO : OrthoRows (fun j : Option J => j.elim w B) := by
    classical
    intro j k
    cases j <;> cases k
    · simpa only [Option.elim,ite_true,sq] using hw
    · simpa [mul_comm] using hp _
    · simpa using hp _
    · simpa using ho _ _
  apply (halfCap_iff_leverage hO).mpr
  intro i
  simpa [leverage,Fintype.sum_option,add_comm] using hl i

abbrev SignedSite (n k : ℕ) := Fin n ⊕ (Fin k × Fin 4)

def signedPilotRow (n k : ℕ) : SignedSite n k → ℝ
  | .inl _ => 1/√(n:ℝ)
  | .inr _ => 0

def signedGroupRow (n k : ℕ) (j : Fin k) : SignedSite n k → ℝ
  | .inl _ => 0
  | .inr (g,i) => if g = j then signedContrast4 i else 0

def signedFirstRows (n k : ℕ) (j : Option (Fin k)) : SignedSite n k → ℝ :=
  j.elim (signedPilotRow n k) (signedGroupRow n k)

def signedWeightEnergy {k : ℕ} (D : Fin k → ℝ) := ∑ j, signedWeight 2 0.497 (D j)^2

def signedNormalizedRow {k : ℕ} (n : ℕ) (D : Fin k → ℝ) : SignedSite n k → ℝ
  | .inl _ => 0
  | .inr (j,i) => (signedWeight 2 0.497 (D j)/√(signedWeightEnergy D))*signedTotal2 i

theorem signed_pilot_unit {n k : ℕ} (hn : 0 < n) :
    (∑ i, signedPilotRow n k i ^ 2) = 1 := by
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [signedPilotRow,Fintype.sum_sum_type,Real.sq_sqrt,Nat.cast_nonneg,hne]

theorem signed_group_inner {n k : ℕ} (a b : Fin k) :
    (∑ i, signedGroupRow n k a i*signedGroupRow n k b i) = if a=b then 1 else 0 := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [signedGroupRow,zero_mul,Finset.sum_const_zero,zero_add]
  have hi (g : Fin k) :
      (∑ i : Fin 4, (if g = a then signedContrast4 i else 0) *
        (if g = b then signedContrast4 i else 0)) = if g=a ∧ g=b then 1 else 0 := by
    by_cases ha : g=a <;> by_cases hb : g=b <;> simp [ha,hb,← sq,signedContrast4_unit]
  simp_rw [hi]
  by_cases hab : a=b
  · subst b
    simp
  · have he (g : Fin k) : ¬(g=a ∧ g=b) := fun ⟨ha,hb⟩ => hab (ha.symm.trans hb)
    simp [he,hab]

theorem signed_first_ortho {n k : ℕ} (hn : 0 < n) : OrthoRows (signedFirstRows n k) := by
  classical
  intro a b
  cases a <;> cases b
  · simpa only [signedFirstRows,Option.elim,ite_true,sq] using (signed_pilot_unit (k := k) hn)
  · simp [signedFirstRows,signedPilotRow,signedGroupRow,Fintype.sum_sum_type]
  · simp [signedFirstRows,signedPilotRow,signedGroupRow,Fintype.sum_sum_type]
  · simpa [signedFirstRows] using signed_group_inner (n := n) _ _

theorem signed_first_leverage_pilot {n k : ℕ} (i : Fin n) :
    leverage (signedFirstRows n k) (Sum.inl i) = 1/n := by
  simp [leverage,Fintype.sum_option,signedFirstRows,signedPilotRow,signedGroupRow,
    Real.sq_sqrt,Nat.cast_nonneg]

theorem signed_first_leverage_group {n k : ℕ} (j : Fin k) (i : Fin 4) :
    leverage (signedFirstRows n k) (Sum.inr (j,i)) = signedContrast4 i^2 := by
  classical
  simp [leverage,Fintype.sum_option,signedFirstRows,signedPilotRow,signedGroupRow,ite_pow]

theorem signed_contrast_square (i : Fin 4) :
    signedContrast4 i^2 = if i.val < 2 then 0.497 else 0.003 := by
  fin_cases i <;> simp [signedContrast4,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.497),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.003)]

theorem signed_total_square (i : Fin 4) :
    signedTotal2 i^2 = if i.val < 2 then (1:ℝ)/2 else 0 := by
  fin_cases i <;> simp [signedTotal2]

theorem signed_first_cap {n k : ℕ} (hn : 2 ≤ n) : HalfCap (signedFirstRows n k) := by
  apply (halfCap_iff_leverage (signed_first_ortho (by omega))).mpr
  intro i
  cases i with
  | inl i =>
    rw [signed_first_leverage_pilot]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  | inr ij =>
    rw [signed_first_leverage_group,signed_contrast_square]
    split <;> norm_num

theorem signed_normalized_unit {n k : ℕ} {D : Fin k → ℝ} (hE : 0 < signedWeightEnergy D) :
    (∑ i, signedNormalizedRow n D i^2) = 1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [signedNormalizedRow,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_add,
    mul_pow,← Finset.mul_sum,signedTotal2_unit,mul_one,div_pow,Real.sq_sqrt hE.le,
    ← Finset.sum_div]
  exact div_self hE.ne'

theorem signed_normalized_perp {n k : ℕ} (D : Fin k → ℝ) (j : Option (Fin k)) :
    (∑ i, signedFirstRows n k j i * signedNormalizedRow n D i) = 0 := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  cases j with
  | none => simp [signedFirstRows,signedPilotRow,signedNormalizedRow]
  | some a =>
    simp only [signedFirstRows,Option.elim,signedGroupRow,signedNormalizedRow,mul_zero,
      Finset.sum_const_zero,zero_add]
    apply Finset.sum_eq_zero
    intro g _
    by_cases he : g=a
    · subst g
      let w := signedWeight 2 0.497 (D a)/√(signedWeightEnergy D)
      calc
        _ = w*(∑ i, signedContrast4 i * signedTotal2 i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [w]
          ring
        _ = 0 := by rw [signedContrast4_perp,mul_zero]
    · simp [he]

theorem signed_active_cap {n k : ℕ} (hn : 2 ≤ n) (D : Fin k → ℝ)
    (hs : 213 ≤ signedWeightEnergy D) :
    HalfCap (fun j : Option (Option (Fin k)) => j.elim (signedNormalizedRow n D) (signedFirstRows n k)) := by
  have hE : 0 < signedWeightEnergy D := lt_of_lt_of_le (by norm_num) hs
  apply signed_cap_append_ortho (signed_first_ortho (by omega)) (signed_normalized_unit hE)
    (signed_normalized_perp D)
  intro i
  cases i with
  | inl i =>
    rw [signed_first_leverage_pilot]
    simpa [signedNormalizedRow] using
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn))
  | inr ij =>
    obtain ⟨j,i⟩ := ij
    rw [signed_first_leverage_group,signed_contrast_square,signedNormalizedRow,mul_pow,
      signed_total_square,div_pow,Real.sq_sqrt hE.le]
    split
    · have h := signed_weighted_leverage D j hs
      change 0.497 + signedWeight 2 0.497 (D j)^2/(2*signedWeightEnergy D) < (1:ℝ)/2 at h
      convert h.le using 1
      field_simp
    · simp_all
      norm_num

abbrev SignedSlot (k : ℕ) := Option (Option (Fin k))

theorem signed_card_site (n k : ℕ) : Fintype.card (SignedSite n k) = n+4*k := by
  simp [SignedSite,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

theorem signed_card_slot (k : ℕ) : Fintype.card (SignedSlot k) = k+2 := by
  simp [SignedSlot,Nat.add_assoc]

def signedScores {k : ℕ} (a : SignedSlot k → ℝ) (j : Fin k) := a (some (some j))

theorem signed_scores_meas {k : ℕ} (j : Fin k) :
    Measurable (fun a : SignedSlot k → ℝ => signedScores a j) :=
  measurable_pi_apply _

theorem signed_energy_meas (k : ℕ) :
    Measurable (fun a : SignedSlot k → ℝ => signedWeightEnergy (signedScores a)) := by
  apply Finset.measurable_sum
  intro j _
  exact ((signedWeight_meas 2 0.497).comp (signed_scores_meas j)).pow_const 2

def signedAdaptiveNext {k : ℕ} (n : ℕ) (a : SignedSlot k → ℝ) (j : SignedSlot k) :
    SignedSite n k → ℝ :=
  j.elim (if 213 ≤ signedWeightEnergy (signedScores a)
    then signedNormalizedRow n (signedScores a) else 0) (fun _ => 0)

theorem signed_adaptiveNext_meas {n k : ℕ} (j : SignedSlot k) (i : SignedSite n k) :
    Measurable (fun a => signedAdaptiveNext n a j i) := by
  cases j with
  | some j => exact measurable_const
  | none =>
    have hE := signed_energy_meas k
    have hs : MeasurableSet {a : SignedSlot k → ℝ | (213:ℝ) ≤ signedWeightEnergy (signedScores a)} :=
      measurableSet_le measurable_const hE
    cases i with
    | inl i =>
      simp only [signedAdaptiveNext,Option.elim,ite_apply,signedNormalizedRow,Pi.zero_apply,ite_self]
      exact measurable_const
    | inr ji =>
      obtain ⟨r,i⟩ := ji
      have hw := (signedWeight_meas 2 0.497).comp (signed_scores_meas r)
      simp only [signedAdaptiveNext,Option.elim,ite_apply,signedNormalizedRow,Pi.zero_apply]
      exact Measurable.ite hs ((hw.div (Real.continuous_sqrt.measurable.comp hE)).mul_const _)
        measurable_const

def signedDecode {k : ℕ} (n : ℕ) (y : ℝ) (a b : SignedSlot k → ℝ) :=
  let pilot := a (some none)/√(n:ℝ)
  let D := signedScores a
  let E := signedWeightEnergy D
  if 213 ≤ E then
    pilot + (capBiasUnit*y/k)*(√E*b none-√2*pilot*∑ j, signedWeight 2 0.497 (D j))
  else pilot

theorem signed_decode_meas {n k : ℕ} (y : ℝ) :
    Measurable (fun z : (SignedSlot k → ℝ) × (SignedSlot k → ℝ) => signedDecode n y z.1 z.2) := by
  have hp : Measurable (fun z : (SignedSlot k → ℝ) × (SignedSlot k → ℝ) =>
      z.1 (some none)/√(n:ℝ)) := ((measurable_pi_apply _).comp measurable_fst).div_const _
  have hb : Measurable (fun z : (SignedSlot k → ℝ) × (SignedSlot k → ℝ) => z.2 none) :=
    (measurable_pi_apply _).comp measurable_snd
  have hE := (signed_energy_meas k).comp (measurable_fst :
    Measurable (Prod.fst : (SignedSlot k → ℝ) × (SignedSlot k → ℝ) → SignedSlot k → ℝ))
  have hw : Measurable (fun z : (SignedSlot k → ℝ) × (SignedSlot k → ℝ) =>
      ∑ j, signedWeight 2 0.497 (signedScores z.1 j)) := by
    apply Finset.measurable_sum
    intro j _
    exact ((signedWeight_meas 2 0.497).comp (signed_scores_meas j)).comp measurable_fst
  exact Measurable.ite (measurableSet_le measurable_const hE)
    (hp.add ((((Real.continuous_sqrt.measurable.comp hE).mul hb).sub
      ((measurable_const.mul hp).mul hw)).const_mul _)) hp

/-- The initial batch reads the pilot and contrasts. One possible slot remains. -/
def signedAdaptivePlan (n k : ℕ) (y : ℝ) : LinearPlan (SignedSite n k) (SignedSlot k) noSeed.space where
  first _ j := j.elim 0 (signedFirstRows n k)
  next z := signedAdaptiveNext n z.2
  decode z := signedDecode n y z.2.1 z.2.2
  mfirst _ _ := measurable_const
  mnext j i := (signed_adaptiveNext_meas j i).comp measurable_snd
  mdecode := (signed_decode_meas y).comp measurable_snd
  budget := by
    intro _ j
    cases j
    · exact Or.inl rfl
    · exact Or.inr fun _ => rfl

theorem signed_adaptive_allowed {n k : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    AllowedPlan HalfCap true (signedAdaptivePlan n k y) := by
  refine ⟨fun z => ?_,by simp⟩
  let D := signedScores (pilotAnswers (signedAdaptivePlan n k y) z)
  have hshape : realizedRows (signedAdaptivePlan n k y) z =
      fun j : SignedSlot k =>
        j.elim (if 213 ≤ signedWeightEnergy D then signedNormalizedRow n D else 0)
          (signedFirstRows n k) := by
    funext j i
    cases j with
    | none =>
      change (0:ℝ) + (if 213 ≤ signedWeightEnergy D then signedNormalizedRow n D else 0) i = _
      exact zero_add _
    | some j => simp [realizedRows,nextRows,signedAdaptivePlan,signedAdaptiveNext]
  rw [hshape]
  split
  · exact signed_active_cap hn D ‹_›
  · exact signed_cap_with_zero (signed_first_cap hn)

theorem signed_normalized_read {n k : ℕ} {D : Fin k → ℝ}
    (hE : 0 < signedWeightEnergy D) (x : SignedSite n k → ℝ) :
    √(signedWeightEnergy D)*rowRead (signedNormalizedRow n D) x =
      ∑ j, signedWeight 2 0.497 (D j)*rowRead signedTotal2 (fun i => x (Sum.inr (j,i))) := by
  rw [rowRead,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [signedNormalizedRow,zero_mul,Finset.sum_const_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rowRead,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : √(signedWeightEnergy D) ≠ 0 := (Real.sqrt_pos_of_pos hE).ne'
  field_simp

end
end V8.RealModel


