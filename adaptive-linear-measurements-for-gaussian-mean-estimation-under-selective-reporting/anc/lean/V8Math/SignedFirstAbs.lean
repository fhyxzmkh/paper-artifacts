import V8Math.SignedFirstScalar
import V8Math.SignedReference

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_active_sum_lp {h : ℝ → ℝ} (hh : BandShape h) (S : Finset (Fin 4)) :
    MemLp (fun z : Fin 4 → ℝ => ∑ i ∈ S, h (z i)) 2 (gaussianRows (Fin 4)) := by
  have hl : MemLp h 2 standardG :=
    MemLp.of_bound hh.meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hh.bound x)
  exact memLp_finsetSum _ (fun i _ => hl.comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 4 => standardG) i))

theorem signed_active_sum_second {h : ℝ → ℝ} (hh : BandShape h) (S : Finset (Fin 4)) :
    (∫ z : Fin 4 → ℝ, (∑ i ∈ S, h (z i))^2 ∂gaussianRows (Fin 4)) ≤ S.card := by
  let P := gaussianRows (Fin 4)
  have hl : MemLp h 2 standardG :=
    MemLp.of_bound hh.meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hh.bound x)
  have hsz : (∫ z, h z^2 ∂standardG) ≤ 1 := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hl.integrable_sq (integrable_const (1:ℝ)) (fun z => by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hh.bound z) 2)
  have hi (i : Fin 4) : MemLp (fun z : Fin 4 → ℝ => h (z i)) 2 P :=
    hl.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 => standardG) i)
  have hm (i j : Fin 4) :
      Integrable (fun z : Fin 4 → ℝ => h (z i)*h (z j)) P := (hi i).integrable_mul (hi j)
  have eq (i j : Fin 4) :
      (∫ z, h (z i)*h (z j) ∂P) = if i=j then ∫ x, h x^2 ∂standardG else 0 := by
    by_cases he : i=j
    · subst j
      simpa only [P,gaussianRows,ite_true,← sq] using
        sample_eval standardG i (f := fun x => h x^2) (hh.meas.pow_const _)
    · rw [ite_eq_right he]
      have hind := iIndepFun_pi (μ := fun _ : Fin 4 => standardG) (X := fun _ x => h x)
        (fun _ => hh.meas.aemeasurable)
      have hv := (hind.indepFun he).integral_mul_eq_mul_integral
        (hh.meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hh.meas.comp (measurable_pi_apply j)).aestronglyMeasurable
      rw [sample_eval standardG i hh.meas,sample_eval standardG j hh.meas,hh.zero,zero_mul] at hv
      exact hv
  change (∫ z, (∑ j ∈ S, h (z j))^2 ∂P) ≤ _
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hm i j))]
  have hsum (i : Fin 4) (hi' : i ∈ S) :
      (∫ z, ∑ j ∈ S, h (z i)*h (z j) ∂P) = ∫ x, h x^2 ∂standardG := by
    rw [integral_finsetSum _ (fun j _ => hm i j)]
    simp [eq,hi']
  have hf : (∑ i ∈ S, (∫ z, ∑ j ∈ S, h (z i)*h (z j) ∂P)) =
      ∑ _ ∈ S, ∫ x, h x^2 ∂standardG :=
    Finset.sum_congr rfl hsum
  rw [hf,Finset.sum_const,nsmul_eq_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsz (by positivity : 0 ≤ (S.card:ℝ))

theorem signed_first_coeff_abs (a v : Fin 4 → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (1/2)) (ha : rowRead a a = 1) (hv : rowRead v v = 1)
    (hav : rowRead a v = 0)
    (hact : ∀ i, v i = 0 ∨ (a i)^2 = p)
    {h : ℝ → ℝ} (hh : BandShape h) {m : ℕ}
    (hm : (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ m) :
    |∫ z, signedWeightedTotal a v d p z*signedDegree h 1 z ∂gaussianRows (Fin 4)| ≤
      √(signedWeightVariance d p)*√(m:ℝ) := by
  let P := gaussianRows (Fin 4)
  let K := signedWeightedTotal a v d p
  let S := Finset.univ.filter (fun i => v i ≠ 0)
  have hpc : p ∈ Icc (0:ℝ) (3/4) := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hK : MemLp K 2 P := signed_weighted_total_lp a v hpc
  have hi (i : Fin 4) : Integrable (fun z => K z*h (z i)) P := by
    have hb : UniformBound (fun z : Fin 4 → ℝ => h (z i)) := ⟨1,zero_le_one,fun z => hh.bound _⟩
    exact hb.mul_integrable (hh.meas.comp (measurable_pi_apply _)) (hK.integrable (by norm_num))
  have hz (i : Fin 4) (hzi : v i = 0) : (∫ z, K z*h (z i) ∂P) = 0 := by
    rw [show (∫ z, K z*h (z i) ∂P) = _
      from signed_weighted_total_coordinate i a v hpc ha hav (hact i) hh,hzi,mul_zero,zero_mul]
  have hrepl :
      (∫ z, K z*signedDegree h 1 z ∂P) = ∫ z, K z*(∑ i ∈ S, h (z i)) ∂P := by
    simp_rw [signed_degree_one,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hi i)]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    · exact hz i (not_not.mp ‹¬v i ≠ 0›)
  change |∫ z, K z*signedDegree h 1 z ∂P| ≤ _
  rw [hrepl]
  refine (integral_cauchy hK (signed_active_sum_lp hh S)).trans ?_
  rw [(signed_total_reference_moments ha hv hav hp).2.1]
  have hm' : (S.card:ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((signed_active_sum_second hh S).trans hm'))
    (Real.sqrt_nonneg _)

end
end V8.RealModel
