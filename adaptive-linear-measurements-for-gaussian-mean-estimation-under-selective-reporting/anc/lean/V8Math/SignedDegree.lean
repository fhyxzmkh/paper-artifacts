import V8Math.SignedShape

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedInteraction (h : ℝ → ℝ) (S : Finset (Fin 4)) (x : Fin 4 → ℝ) :=
  ∏ i ∈ S, h (x i)

def signedDegree (h : ℝ → ℝ) (j : ℕ) (x : Fin 4 → ℝ) :=
  ∑ S ∈ Finset.univ.powersetCard j, signedInteraction h S x

theorem signed_interaction_bound {h : ℝ → ℝ} (hh : BandShape h)
    (S : Finset (Fin 4)) (x : Fin 4 → ℝ) : |signedInteraction h S x| ≤ 1 := by
  rw [signedInteraction,Finset.abs_prod]
  simpa using (Finset.prod_le_prod₀ (s := S) (g := fun _ => (1:ℝ))
    (fun _ _ => abs_nonneg _) (fun _ _ => hh.bound _))

theorem signed_interaction_lp {h : ℝ → ℝ} (hh : BandShape h) (S : Finset (Fin 4)) :
    MemLp (signedInteraction h S) 2 (gaussianRows (Fin 4)) := by
  have hm : Measurable (signedInteraction h S) :=
    Finset.measurable_prod _ (fun i _ => hh.meas.comp (measurable_pi_apply i))
  exact MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact signed_interaction_bound hh S x)

theorem signed_degree_bound {h : ℝ → ℝ} (hh : BandShape h) (j : ℕ) (x : Fin 4 → ℝ) :
    |signedDegree h j x| ≤ Nat.choose 4 j := by
  rw [signedDegree]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := Finset.sum_le_sum (s := Finset.univ.powersetCard j) (g := fun _ => (1:ℝ))
    (fun S _ => signed_interaction_bound hh S x)
  simpa [Finset.card_powersetCard] using h

theorem signed_degree_expansion (h : ℝ → ℝ) (ε : ℝ) (y : Fin 4 → ℝ) :
    tensorTerm 4 (shapeWeight ε h) y = ∑ j ∈ Finset.range 5, ε^j*signedDegree h j y := by
  simp only [tensorTerm,shapeWeight]
  rw [Finset.prod_one_add,Finset.sum_powerset,Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [signedDegree,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hS).2]
  rfl

theorem signed_interaction_cross {h : ℝ → ℝ} (hh : BandShape h) (S T : Finset (Fin 4)) :
    (∫ y, signedInteraction h S y * signedInteraction h T y ∂gaussianRows (Fin 4)) =
      if S=T then (∫ z, h z^2 ∂standardG)^S.card else 0 := by
  classical
  let f (U : Finset (Fin 4)) (i : Fin 4) (z : ℝ) := if i∈U then h z else 1
  have eq (U : Finset (Fin 4)) (y : Fin 4 → ℝ) : signedInteraction h U y = ∏ i, f U i (y i) := by
    simp [signedInteraction,f,Finset.prod_ite_mem]
  simp_rw [eq,← Finset.prod_mul_distrib]
  rw [gaussianRows,integral_fintype_prod_eq_prod (fun i z => f S i z * f T i z)]
  by_cases he : S=T
  · subst T
    rw [ite_eq_left (rfl : S=S)]
    have hstep (i : Fin 4) :
        (∫ z, f S i z*f S i z ∂standardG) =
          if i ∈ S then (∫ z, h z^2 ∂standardG) else 1 := by
      by_cases hib : i ∈ S <;> simp [f,hib,sq]
    simp_rw [hstep]
    rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  · rw [ite_eq_right he]
    have hdiff : ∃ i, ¬(i∈S ↔ i∈T) := not_forall.mp fun hx => he (Finset.ext hx)
    obtain ⟨i,hi⟩ := hdiff
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hS : i∈S
    · have hT : i∉T := fun ht => hi ⟨fun _ => ht,fun _ => hS⟩
      simp [f,hS,hT,hh.zero]
    · have hT : i∈T := by by_contra hn; exact hi (iff_of_false hS hn)
      simp [f,hS,hT,hh.zero]

theorem signed_degree_second {h : ℝ → ℝ} (hh : BandShape h) (j : ℕ) :
    (∫ y, signedDegree h j y ^ 2 ∂gaussianRows (Fin 4)) ≤ Nat.choose 4 j := by
  classical
  let P := gaussianRows (Fin 4)
  let U := (Finset.univ : Finset (Fin 4)).powersetCard j
  let b := ∫ z, h z^2 ∂standardG
  have h0 : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have hb : b ≤ 1 := by
    have hpoint (z : ℝ) : h z^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hh.bound z) 2
    have hi : MemLp h 2 standardG := MemLp.of_bound hh.meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hh.bound x)
    simpa using integral_mono hi.integrable_sq (integrable_const (1:ℝ)) hpoint
  have hi (S T : Finset (Fin 4)) : Integrable
      (fun x => signedInteraction h S x * signedInteraction h T x) P :=
    (signed_interaction_lp hh S).integrable_mul (signed_interaction_lp hh T)
  have he (S : Finset (Fin 4)) (x : Fin 4 → ℝ) :
      signedInteraction h S x * signedDegree h j x =
        ∑ T ∈ U, signedInteraction h S x * signedInteraction h T x := by
    simp only [U,signedDegree,Finset.mul_sum]
  change (∫ y, signedDegree h j y ^ 2 ∂P) ≤ _
  simp_rw [sq,show ∀ x, signedDegree h j x * signedDegree h j x =
      ∑ S ∈ U, signedInteraction h S x * signedDegree h j x from fun x => by
        unfold signedDegree
        exact Finset.sum_mul _ _ _]
  simp_rw [he]
  rw [integral_finsetSum _ (fun S _ => integrable_finsetSum _ (fun T _ => hi S T))]
  have hstep (S) (hS : S∈U) :
      (∫ y, ∑ T ∈ U, signedInteraction h S y*signedInteraction h T y ∂P) ≤ (1:ℝ) := by
    rw [integral_finsetSum _ (fun T _ => hi S T)]
    change (∑ T ∈ U, ∫ y, signedInteraction h S y*signedInteraction h T y ∂gaussianRows (Fin 4)) ≤ _
    simp_rw [signed_interaction_cross hh]
    rw [Finset.sum_ite_eq_of_mem U S _ hS]
    exact pow_le_one₀ h0 hb
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  change (((Finset.univ : Finset (Fin 4)).powersetCard j).card:ℝ) = _
  rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

end
end V8.RealModel


