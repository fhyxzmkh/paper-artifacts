import V8Math.SteinEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {d : ℝ} {B : J → Option I → ℝ} {p : ℕ}

theorem mill_kernel_total (hd : d ∈ Ioc (0:ℝ) 0.021) (ho : OrthoRows B) (hs : CenterSpace 0.1 B)
    (hm : Fintype.card J ≤ p) (hn : 0 < Fintype.card I) :
    (∑ j, ∫ x, (millDuo I).kernelRow d (millAxis0 I 0.1) (B j) x^2 ∂(millDuo I).law d) ≤
    (p*(1.025*0.012)^2+100*millUnit^4)/Fintype.card I := by
  have he (j : J) : rowRead (B j) (B j) = 1 := by simpa [rowRead] using ho j j
  have hj (j : J) :
      (∫ x, (millDuo I).kernelRow d (millAxis0 I 0.1) (B j) x^2 ∂(millDuo I).law d) ≤
      ((1.025*0.012)^2 + 100*millUnit^4*B j none^2)/(Fintype.card I+100) :=
    fair_second_bound (R := fun s => ((millDuo I).branch s).law d)
      ((millDuo I).kernelRow_meas d (millAxis0 I 0.1) (B j)) ((millDuo I).kernelRow_bound hd.1 _ _)
      (mill_branch_kernel hd (he j) (millAxis0_silent hs j))
  apply (Finset.sum_le_sum fun j _ => hj j).trans
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  have hh : (Fintype.card J:ℝ) ≤ p := by exact_mod_cast hm
  exact div_le_div₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
      (mul_le_of_le_one_right (by positivity) (hs.available ho).le))
    (by positivity) (le_add_of_nonneg_right (by norm_num))

theorem mill_duo_cross (h : MillRange (Fintype.card I) p d)
    (ho : OrthoRows B) (hs : CenterSpace 0.1 B) (hm : Fintype.card J ≤ p)
    {b : (J → ℝ) → ℝ} (hv : ConditionalView (steinRead B) ((millDuo I).law d) fairSign b)
    (hb : UniformBound b) :
    |∫ x, b (steinRead B x)*rowRead (millAxis0 I 0.1) x.2 ∂(millDuo I).law d| ≤
      millC (Fintype.card I) p d := by
  have hn : 0 < Fintype.card I := by have := h.reports;omega
  have hd := h.D
  let c := millAxis0 I 0.1
  let r := millDuo I
  obtain ⟨G,hG⟩ := gradient_exists hd.1 hv hb
  have hf (j : J) : MemLp (fun x => G j (steinRead B x)) 2 (r.law d) :=
    ((hG j).2.comp (steinRead B)).two ((hG j).1.1.comp (steinRead_meas B))
  have hk (j : J) : MemLp (r.kernelRow d c (B j)) 2 (r.law d) :=
    (r.kernelRow_bound hd.1 _ _).two (r.kernelRow_meas _ _ _)
  rw [hG.row ho hd.1 hv hb]
  apply (vector_integral_cs hf hk).trans
  apply Real.sqrt_le_sqrt
  have hh : (Fintype.card J:ℝ) ≤ p := by exact_mod_cast hm
  have hx := (mill_gradient_total hd.1 ho hv hb hG).trans (mul_le_mul_of_nonneg_right hh h.F_range.1)
  have hy := mill_kernel_total hd ho hs hm hn
  have h₀ : 0 ≤ ∑ j, ∫ x, r.kernelRow d c (B j) x^2 ∂r.law d :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  apply (mul_le_mul hx hy h₀ (mul_nonneg (Nat.cast_nonneg _) h.F_range.1)).trans
  exact le_of_eq (by ring)

end
end V8.RealModel
