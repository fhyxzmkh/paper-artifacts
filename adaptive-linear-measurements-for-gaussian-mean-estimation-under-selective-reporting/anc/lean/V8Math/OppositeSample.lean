import V8Math.OppositeFrechet
import V8Math.OrderLipschitz

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel.Ranks
noncomputable section

private def pairProduct {n : ℕ} (F G : Reports n → ℝ) (z : Fin n → ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (F (fun i => (z i).1)*G (fun i => (z i).2))

private theorem pairProduct_meas {n : ℕ} {F G : Reports n → ℝ}
    (mF : Measurable F) (mG : Measurable G) : Measurable (pairProduct F G) :=
  ((mF.comp (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i))).mul
   (mG.comp (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)))).ennreal_ofReal

private theorem pi_split_lintegral {A : Type*} [MeasurableSpace A] {n : ℕ}
    (κ : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (κ i)]
    {f : (Fin (n+1) → A) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z, f z ∂Measure.pi κ) =
      ∫⁻ a, (∫⁻ v, f (Fin.cons a v) ∂Measure.pi (fun i : Fin n => κ i.succ)) ∂κ 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
  have hE : ∀ z, e.symm z = Fin.cons z.1 z.2 := by
    intro z
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e]
    · simp [e]
  have hP := (measurePreserving_piFinSuccAbove κ 0).symm
  have heq := hP.lintegral_comp mf
  rw [← heq]
  let h : A × (Fin n → A) → ℝ≥0∞ := f ∘ e.symm
  have mh : Measurable h := mf.comp e.symm.measurable
  change (∫⁻ z, h z ∂(κ 0).prod (Measure.pi (fun i : Fin n => κ (Fin.succAbove 0 i)))) = _
  rw [lintegral_prod h mh.aemeasurable]
  simp only [Fin.succAbove_zero,h,Function.comp_apply,hE]

theorem coordinate_product_min {n : ℕ} (κ ν₁ : Fin n → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (κ i)] [∀ i, IsProbabilityMeasure (ν₁ i)]
    (compare : ∀ (i : Fin n) {f g : ℝ → ℝ}, Antitone f → Antitone g →
      (∀ x, 0 ≤ f x) →
      (∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂ν₁ i) ≤
        ∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂κ i)
    {F G : Reports n → ℝ} (mF : Measurable F) (mG : Measurable G)
    (hF : Antitone F) (hG : Antitone G) (hF0 : ∀ u, 0 ≤ F u) :
    (∫⁻ z, pairProduct F G z ∂Measure.pi ν₁) ≤
      ∫⁻ z, pairProduct F G z ∂Measure.pi κ := by
  induction n with
  | zero =>
    have hf : ∀ z : Fin 0 → ℝ × ℝ, pairProduct F G z = pairProduct F G (fun _ => (0,0)) :=
      fun z => congrArg _ (Subsingleton.elim z _)
    simp only [hf,lintegral_const,measure_univ,mul_one,le_rfl]
  | succ n ih =>
    let L : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ≥0∞ := fun z => pairProduct F G (Fin.cons z.1 z.2)
    have mL : Measurable L := by
      apply (pairProduct_meas mF mG).comp
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using (measurable_fst : Measurable
          (Prod.fst : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ × ℝ))
      · simpa only [Fin.cons_succ,Function.comp_def] using (measurable_pi_apply j).comp
          (measurable_snd : Measurable (Prod.snd : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → Fin n → ℝ × ℝ))
    let ν := Measure.pi (fun i : Fin n => ν₁ i.succ)
    let κ' := fun i : Fin n => κ i.succ
    let P := Measure.pi κ'
    have hmeas (a : ℝ) :
        Measurable (Fin.cons (α := fun _ : Fin (n+1) => ℝ) a) := by
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; exact measurable_const
      · simpa only [Fin.cons_succ] using (measurable_pi_apply j)
    have monoHead (u : Reports n) : Monotone (fun a : ℝ => Fin.cons (α := fun _ : Fin (n+1) => ℝ) a u) := by
      intro a b hab i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hab
      · simp only [Fin.cons_succ]; exact le_rfl
    have monoTail (a : ℝ) : Monotone (Fin.cons (α := fun _ : Fin (n+1) => ℝ) a) := by
      intro u v huv i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; exact le_rfl
      · simpa only [Fin.cons_succ] using huv j
    have hHead (v : Fin n → ℝ × ℝ) :
        (∫⁻ a, L (a,v) ∂ν₁ 0) ≤ ∫⁻ a, L (a,v) ∂κ 0 := by
      let f := fun x => F (Fin.cons x (fun i => (v i).1))
      let g := fun x => G (Fin.cons x (fun i => (v i).2))
      have he (a : ℝ × ℝ) : L (a,v) = ENNReal.ofReal (f a.1*g a.2) := by
        have hs (p : (ℝ × ℝ) → ℝ) : (fun i => p (Fin.cons (α := fun _ : Fin (n+1) => ℝ × ℝ) a v i)) =
            Fin.cons (α := fun _ : Fin (n+1) => ℝ) (p a) (fun i => p (v i)) := by
          funext i
          refine Fin.cases (by simp) (fun j => by simp) i
        simp only [L,pairProduct,f,g,hs Prod.fst,hs Prod.snd]
      simp_rw [he]
      exact compare 0 (fun _ _ hab => hF (monoHead _ hab))
        (fun _ _ hab => hG (monoHead _ hab)) (fun x => hF0 _)
    have hTail (a : ℝ × ℝ) : (∫⁻ v, L (a,v) ∂ν) ≤ ∫⁻ v, L (a,v) ∂P := by
      let f := fun u => F (Fin.cons a.1 u)
      let g := fun u => G (Fin.cons a.2 u)
      have he (v : Fin n → ℝ × ℝ) : L (a,v) = pairProduct f g v := by
        have hs (p : (ℝ × ℝ) → ℝ) : (fun i => p (Fin.cons (α := fun _ : Fin (n+1) => ℝ × ℝ) a v i)) =
            Fin.cons (α := fun _ : Fin (n+1) => ℝ) (p a) (fun i => p (v i)) := by
          funext i
          refine Fin.cases (by simp) (fun j => by simp) i
        simp only [L,pairProduct,f,g,hs Prod.fst,hs Prod.snd]
      simp_rw [he]
      exact ih κ' (fun i => ν₁ i.succ) (fun i => compare i.succ)
        (mF.comp (hmeas a.1)) (mG.comp (hmeas a.2)) (fun _ _ huv => hF (monoTail a.1 huv))
        (fun _ _ huv => hG (monoTail a.2 huv)) fun _ => hF0 _
    rw [pi_split_lintegral _ (pairProduct_meas mF mG),pi_split_lintegral _ (pairProduct_meas mF mG)]
    change (∫⁻ a, (∫⁻ v, L (a,v) ∂ν) ∂ν₁ 0) ≤
      ∫⁻ a, (∫⁻ v, L (a,v) ∂P) ∂κ 0
    calc
      _ = ∫⁻ v, (∫⁻ a, L (a,v) ∂ν₁ 0) ∂ν := lintegral_lintegral_swap mL.aemeasurable
      _ ≤ ∫⁻ v, (∫⁻ a, L (a,v) ∂κ 0) ∂ν := lintegral_mono hHead
      _ = ∫⁻ a, (∫⁻ v, L (a,v) ∂ν) ∂κ 0 := (lintegral_lintegral_swap mL.aemeasurable).symm
      _ ≤ _ := lintegral_mono hTail

theorem opposite_product_min {n : ℕ} (κ : Fin n → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (κ i)]
    (hX : ∀ i, MeasurePreserving Prod.fst (κ i) uniformCoin)
    (hY : ∀ i, MeasurePreserving Prod.snd (κ i) uniformCoin)
    {F G : Reports n → ℝ} (mF : Measurable F) (mG : Measurable G)
    (hF : Antitone F) (hG : Antitone G) (hF0 : ∀ u, 0 ≤ F u) :
    (∫⁻ z, pairProduct F G z ∂Measure.pi (fun _ : Fin n => oppositeUniform)) ≤
      ∫⁻ z, pairProduct F G z ∂Measure.pi κ :=
  coordinate_product_min κ (fun _ => oppositeUniform)
    (fun i _ _ hf hg h0 => opposite_pair_product (hX i) (hY i) hf hg h0) mF mG hF hG hF0

theorem order_coordinate_mono {n : ℕ} (i : Fin n) : Monotone (order i) := by
  intro u v huv
  apply le_of_not_gt
  intro h
  have hx : i.val < below v (order i u) := (order_lt i v (order i u)).mp h
  have hc : below v (order i u) ≤ below u (order i u) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : v j < order i u
    · simp only [ite_eq_left hj,ite_eq_left ((huv j).trans_lt hj),le_rfl]
    · simp only [ite_eq_right hj]; exact Nat.zero_le _
  exact (lt_irrefl _) ((order_lt i u (order i u)).mpr (hx.trans_le hc))

theorem average_coordinate_anti {n : ℕ} (k : ℕ) {f : ℝ → ℝ} (hf : Antitone f) :
    Antitone (average (n := n) k f) := by
  intro u v huv
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hf (order_coordinate_mono i huv)) (by unfold entry; split_ifs <;> norm_num)

end
end V8.RealModel.Ranks
