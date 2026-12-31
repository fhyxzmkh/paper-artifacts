import V8Math.OppositeSample
import V8Math.OrderLp

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.Ranks
noncomputable section

def firstOf {n : ℕ} (z : Fin n → ℝ × ℝ) : Reports n := fun i => (z i).1
def secondOf {n : ℕ} (z : Fin n → ℝ × ℝ) : Reports n := fun i => (z i).2

private theorem first_law {n : ℕ} (κ : Fin n → Measure (ℝ × ℝ)) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hκ : ∀ i, MeasurePreserving Prod.fst (κ i) (μ i)) :
    MeasurePreserving firstOf (Measure.pi κ) (Measure.pi μ) :=
  measurePreserving_pi κ μ hκ

private theorem second_law {n : ℕ} (κ : Fin n → Measure (ℝ × ℝ)) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hκ : ∀ i, MeasurePreserving Prod.snd (κ i) (μ i)) :
    MeasurePreserving secondOf (Measure.pi κ) (Measure.pi μ) :=
  measurePreserving_pi κ μ hκ

private theorem opposite_uniform_law (n : ℕ) :
    MeasurePreserving (fun u : Reports n => fun i => (u i,1-u i))
      (uniformSample n) (Measure.pi (fun _ : Fin n => oppositeUniform)) :=
  measurePreserving_pi (fun _ => uniformCoin) (fun _ => oppositeUniform)
    (f := fun _ u => (u,1-u)) (fun _ => ⟨by fun_prop,rfl⟩)

theorem independent_squared_loss_compare {n : ℕ} (κ ν₁ : Fin n → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (κ i)] [∀ i, IsProbabilityMeasure (ν₁ i)]
    (μ ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)]
    (hXa : ∀ i, MeasurePreserving Prod.fst (ν₁ i) (μ i))
    (hYa : ∀ i, MeasurePreserving Prod.snd (ν₁ i) (ν i))
    (hXb : ∀ i, MeasurePreserving Prod.fst (κ i) (μ i))
    (hYb : ∀ i, MeasurePreserving Prod.snd (κ i) (ν i))
    (compare : ∀ (i : Fin n) {f g : ℝ → ℝ}, Antitone f → Antitone g →
      (∀ x, 0 ≤ f x) →
      (∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂ν₁ i) ≤
        ∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂κ i)
    {F G : Reports n → ℝ} (mF : Measurable F) (mG : Measurable G)
    (hF : Antitone F) (hG : Antitone G) {b : ℝ}
    (hFb : ∀ u, F u ∈ Icc 0 b) (hGb : ∀ u, G u ∈ Icc 0 b) :
    (∫ z, (F (firstOf z)-G (secondOf z))^2 ∂Measure.pi κ) ≤
      ∫ z, (F (firstOf z)-G (secondOf z))^2 ∂Measure.pi ν₁ := by
  let A := Measure.pi ν₁
  let B := Measure.pi κ
  let f := F ∘ firstOf
  let g := G ∘ secondOf
  have mf : Measurable f := mF.comp (first_law κ μ hXb).measurable
  have mg : Measurable g := mG.comp (second_law κ ν hYb).measurable
  have hb (z : Fin n → ℝ × ℝ) :
      0 ≤ f z ∧ f z ≤ b ∧ 0 ≤ g z ∧ g z ≤ b :=
    ⟨(hFb _).1,(hFb _).2,(hGb _).1,(hGb _).2⟩
  have hh (P : Measure (Fin n → ℝ × ℝ)) [IsFiniteMeasure P] :
      Integrable (fun z => f z^2) P ∧ Integrable (fun z => g z^2) P ∧
      Integrable (fun z => f z*g z) P := by
    have hb0 : 0 ≤ b := (hFb (fun _ => 0)).1.trans (hFb _).2
    refine ⟨Integrable.of_bound (mf.pow_const 2).aestronglyMeasurable (b*b) ?_,
      Integrable.of_bound (mg.pow_const 2).aestronglyMeasurable (b*b) ?_,
      Integrable.of_bound (mf.mul mg).aestronglyMeasurable (b*b) ?_⟩
    · exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
        exact mul_le_mul (hb z).2.1 (hb z).2.1 (hb z).1 hb0
    · exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
        exact mul_le_mul (hb z).2.2.2 (hb z).2.2.2 (hb z).2.2.1 hb0
    · exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb z).1 (hb z).2.2.1)]
        exact mul_le_mul (hb z).2.1 (hb z).2.2.2 (hb z).2.2.1 hb0
  have hA := hh A
  have hB := hh B
  have hP := coordinate_product_min κ ν₁ compare mF mG hF hG (fun z => (hFb z).1)
  change (∫⁻ z, ENNReal.ofReal (f z*g z) ∂A) ≤ ∫⁻ z, ENNReal.ofReal (f z*g z) ∂B at hP
  rw [← ofReal_integral_eq_lintegral_ofReal hA.2.2 (ae_of_all _ fun z => mul_nonneg (hb z).1 (hb z).2.2.1),
    ← ofReal_integral_eq_lintegral_ofReal hB.2.2 (ae_of_all _ fun z => mul_nonneg (hb z).1 (hb z).2.2.1)] at hP
  have hprod : (∫ z, f z*g z ∂A) ≤ ∫ z, f z*g z ∂B := by
    have hBn := integral_nonneg (μ := B) fun z => mul_nonneg (hb z).1 (hb z).2.2.1
    exact (ENNReal.ofReal_le_ofReal_iff hBn).mp hP
  have hf₂ : (∫ z, f z^2 ∂A) = ∫ z, f z^2 ∂B := by
    have hiA := first_law ν₁ μ hXa
    have hiB := first_law κ μ hXb
    calc
      _ = ∫ u, F u^2 ∂Measure.pi μ := by
        rw [← hiA.map_eq,integral_map hiA.measurable.aemeasurable (mF.pow_const 2).aestronglyMeasurable]
        rfl
      _ = _ := by
        rw [← hiB.map_eq,integral_map hiB.measurable.aemeasurable (mF.pow_const 2).aestronglyMeasurable]
        rfl
  have hg₂ : (∫ z, g z^2 ∂A) = ∫ z, g z^2 ∂B := by
    have hiA := second_law ν₁ ν hYa
    have hiB := second_law κ ν hYb
    calc
      _ = ∫ u, G u^2 ∂Measure.pi ν := by
        rw [← hiA.map_eq,integral_map hiA.measurable.aemeasurable (mG.pow_const 2).aestronglyMeasurable]
        rfl
      _ = _ := by
        rw [← hiB.map_eq,integral_map hiB.measurable.aemeasurable (mG.pow_const 2).aestronglyMeasurable]
        rfl
  have hexpand (P : Measure (Fin n → ℝ × ℝ)) [IsFiniteMeasure P] :
      (∫ z, (f z-g z)^2 ∂P) = (∫ z, f z^2 ∂P)+(∫ z, g z^2 ∂P)-2*(∫ z, f z*g z ∂P) := by
    have hI := hh P
    simp_rw [show ∀ z, (f z-g z)^2 = f z^2+g z^2-2*(f z*g z) from fun _ => by ring]
    have hSum := integral_sub (hI.1.add hI.2.1) (hI.2.2.const_mul 2)
    have hPair := integral_add hI.1 hI.2.1
    simp only [Pi.add_apply] at hSum hPair
    rw [hSum,hPair,integral_const_mul]
  change (∫ z, (f z-g z)^2 ∂B) ≤ ∫ z, (f z-g z)^2 ∂A
  rw [hexpand B,hexpand A,hf₂,hg₂]
  linarith only [hprod]

theorem opposite_squared_loss_max {n : ℕ} (κ : Fin n → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (κ i)]
    (hX : ∀ i, MeasurePreserving Prod.fst (κ i) uniformCoin)
    (hY : ∀ i, MeasurePreserving Prod.snd (κ i) uniformCoin)
    {F G : Reports n → ℝ} (mF : Measurable F) (mG : Measurable G)
    (hF : Antitone F) (hG : Antitone G) {b : ℝ}
    (hFb : ∀ u, F u ∈ Icc 0 b) (hGb : ∀ u, G u ∈ Icc 0 b) :
    (∫ z, (F (firstOf z)-G (secondOf z))^2 ∂Measure.pi κ) ≤
      ∫ u, (F u-G (mirror u))^2 ∂uniformSample n := by
  have h := independent_squared_loss_compare κ (fun _ => oppositeUniform)
    (fun _ => uniformCoin) (fun _ => uniformCoin) (fun _ => opposite_fst) (fun _ => opposite_snd)
    hX hY (fun i _ _ hf hg h0 => opposite_pair_product (hX i) (hY i) hf hg h0)
    mF mG hF hG hFb hGb
  refine h.trans_eq ?_
  have hm := opposite_uniform_law n
  rw [← hm.map_eq]
  have mh : Measurable (fun z : Fin n → ℝ × ℝ => (F (firstOf z)-G (secondOf z))^2) :=
    ((mF.comp (first_law _ _ (fun _ => opposite_fst)).measurable).sub
      (mG.comp (second_law _ _ (fun _ => opposite_snd)).measurable)).pow_const 2
  exact integral_map hm.measurable.aemeasurable mh.aestronglyMeasurable

theorem average_mem_Icc {n : ℕ} (k : ℕ) {b : ℝ} {q : ℝ → ℝ} (hq : ∀ x, q x ∈ Icc 0 b) (u : Reports n) :
    average k q u ∈ Icc 0 ((n:ℝ)*b/k) := by
  have h0 : 0 ≤ b := (hq 0).1.trans (hq 0).2
  have hi (i : Fin n) : 0 ≤ entry k i*q (order i u) ∧ entry k i*q (order i u) ≤ b := by
    by_cases hj : i.val < k
    · simpa only [entry,ite_eq_left hj,one_mul,mem_Icc] using hq (order i u)
    · simp only [entry,ite_eq_right hj,zero_mul,le_rfl,true_and]
      exact h0
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hi i).1) (Nat.cast_nonneg _),?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => (hi i).2
    _ = _ := by simp

theorem opposite_rank_loss_max {n k : ℕ} (κ : Fin n → Measure (ℝ × ℝ))
    [∀ i, IsProbabilityMeasure (κ i)]
    (hX : ∀ i, MeasurePreserving Prod.fst (κ i) uniformCoin)
    (hY : ∀ i, MeasurePreserving Prod.snd (κ i) uniformCoin)
    {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    {b : ℝ} (hfb : ∀ u, f u ∈ Icc 0 b) (hgb : ∀ u, g u ∈ Icc 0 b) :
    (∫ z, (average k f (firstOf z)-average k g (secondOf z))^2 ∂Measure.pi κ) ≤
      ∫ u, (average k f u-average k g (mirror u))^2 ∂uniformSample n := by
  exact opposite_squared_loss_max κ hX hY (average_meas n k hf.measurable) (average_meas n k hg.measurable)
    (average_coordinate_anti k hf) (average_coordinate_anti k hg) (average_mem_Icc k hfb) (average_mem_Icc k hgb)

end
end V8.RealModel.Ranks
