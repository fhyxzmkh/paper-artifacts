import V8Math.PaperCap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def sumPlan (N : ℕ) (S : Type) [MeasurableSpace S] : LinearPlan (Fin N) (Fin 1) S where
  first _ _ _ := 1
  next _ _ _ := 0
  decode z := z.2.1 0 / N
  mfirst _ _ := measurable_const
  mnext _ _ := measurable_const
  mdecode := by fun_prop
  budget _ _ := Or.inr (fun _ => rfl)

variable {N : ℕ} {μ ε : ℝ} {S : Type} [MeasurableSpace S] {h : ℝ → ℝ}

theorem sumPlan_allowed (hn : 2 ≤ N) : AllowedPlan HalfCap false (sumPlan N S) := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro z
  apply halfCap_of_matched
  intro i
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin N) by rw [Fintype.card_fin];exact hn) i
  exact ⟨j,hj,fun _ => rfl⟩

theorem sumPlan_subset (N : ℕ) : SubsetPlan (sumPlan N S) :=
  fun _ _ _ _ => ⟨Or.inr rfl,Or.inl rfl⟩

theorem sumPlan_output (z : S × (Fin N → ℝ)) :
    planOutput (sumPlan N S) z = clipLocation ((∑ i, z.2 i) / N) := by
  simp only [planOutput,sumPlan,pilotAnswers,rowRead,one_mul]

theorem shapeSum_sq (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (hn : 1 ≤ N) :
    (∫ x, ((∑ i, x i) / (N:ℝ))^2 ∂copies (shapeLaw ε h) N) ≤ capSquare ε+(1+ε)/N := by
  let _ := hh.prob he
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₀ : (0:ℝ) < N := by linarith
  simp only [div_pow]
  rw [integral_div,copies_second measurable_id' (hh.lp he) N,hh.mean he]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hh.bias_bound 2
  rw [sq_abs,one_pow] at h₁
  have h₂ : (capBiasUnit*ε*shapeBias h)^2 ≤ capSquare ε := by
    rw [mul_pow,mul_pow,capSquare]
    exact mul_le_of_le_one_right (by positivity) h₁
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg h₀.le (sub_nonneg.mpr hn'))
  have h₄ := mul_le_mul_of_nonneg_left (hh.second he) h₀.le
  have h₅ : 0 ≤ (N:ℝ)*capSquare ε := by unfold capSquare;positivity
  rw [div_le_iff₀ (by positivity)]
  have heq : ((1+ε)/N)*(N:ℝ)^2 = N*(1+ε) := by field_simp
  linarith only [h₃,h₄,h₅,heq]

theorem sumPlan_bound (hn : 2 ≤ N) (he : 0 < ε) (hu : ε ≤ 1) :
    linearMinimax (HalfCap (ι := Fin N) (κ := Fin 1)) false ε ≤
      capSquare ε+(1+ε)/N := by
  apply linearMinimax_le_of_all (seed := noSeed) (sumPlan_allowed hn) he.le
  intro μ hμ P hP
  let _ := hP.1
  obtain ⟨h,hh,hm⟩ := hP.center_shape he hu
  have hε : ε ∈ Icc (0:ℝ) 1 := ⟨he.le,hu⟩
  let _ := hh.prob hε
  let f := fun x : Fin N → ℝ => (∑ i, x i)/(N:ℝ)
  let c := fun x : Fin N → ℝ => fun i => x i-μ
  have mc : MeasurePreserving c (copies P N) (copies (shapeLaw ε h) N) :=
    measurePreserving_pi (fun _ : Fin N => P) (fun _ => shapeLaw ε h)
      (f := fun _ x => x-μ) (fun _ => hm)
  have mp := mc.comp (measurePreserving_snd (μ := noSeed.law))
  have hv : MemLp f 2 (copies (shapeLaw ε h) N) :=
    by simpa only [f,div_eq_mul_inv] using (copies_sum_lp (hh.lp hε) N).mul_const (N:ℝ)⁻¹
  have me : Measurable (fun x => f x^2) := by unfold f;fun_prop
  apply le_trans _ (shapeSum_sq hh hε (by omega : 1 ≤ N))
  rw [preserved_integral mp me]
  apply integral_mono (planLoss_integrable noSeed (sumPlan N _) hμ P)
    (mp.integrable_comp_of_integrable hv.integrable_sq)
  intro z
  have h₀ : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have heq : f (c z.2) = f z.2-μ := by
    simp only [f,c,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  dsimp only [Function.comp_apply]
  rw [sumPlan_output]
  change (clipLocation (f z.2)-μ)^2 ≤ f (c z.2)^2
  rw [heq]
  exact clipLocation_sq hμ _

end
end V8.RealModel
