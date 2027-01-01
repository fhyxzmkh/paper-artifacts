import OrderedSeries
import SpectralCertificate
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]
variable {κ : Type} [Fintype κ]

theorem row_trace (X Y : Rows p E) :
    ⟪X,Y⟫ ≤ ∑ i ∈ range p, svList X i * svList Y i := by
  obtain ⟨ad,an,u,v,hu,hv,ex⟩ := ordered_series X
  obtain ⟨bd,bn,x,y,hx,hy,ey⟩ := ordered_series Y
  have b := weak_trace p _ _ _ _ _ _ hu hx hv hy ad bd an bn rankRow rankRow_inner
  rw [←ex,←ey] at b
  exact b

-- V can be any reference realization of the residual Gram. All compatible R use the same bound.
theorem concrete_spectral (P V R : Fin n → Rows p E)
    (S : Submodule ℝ (Rows p E)) (orth : ∀ i, R i ∈ Sᗮ) (gram : SameGram V R)
    (w : Fin n → ℝ) (D B : Rows p E) (a : κ → Fin n → ℝ) (H : κ → Rows p E)
    (d : κ → ℕ → ℝ)
    (hd : ∀ j, svList (combine (a j) (fun i => P i+R i)) = d j)
    (unit : ‖combine w (fun i => P i+R i)‖ = 1)
    (t r : ℝ) (ht : 0 ≤ t) (pos : 0 < r) (ub : ∀ i, lengths (D+t • B) i ≤ r) :
    let M := combine w (fun i => P i+R i)
    let J := testRows w D a H
    let K := Real.sqrt ((p:ℝ)+2*reward B+‖B‖^2)
    let z := joint J P - residualCost V J S - (∑ j, ∑ i ∈ range p, svList (H j) i*d j i) - t*K
    r⁻¹ • (D+t • B) ∈ actions p E ∧
      (t+min z (z/Real.sqrt p))/r ≤ ⟪r⁻¹ • (D+t • B),M⟫/reward M := by
  intro M J K z
  refine ⟨scale_action _ r pos ub,?_⟩
  obtain ⟨o,e⟩ := rotate_transfer R V gram
  have spec := (diagonalize (stack V)).choose_spec
  have u := projected_penalty J P R S orth (leftBasis (stack V)) spec.1 spec.2.1 o
  simp only [e] at u
  change joint J P - residualCost V J S ≤ joint (testRows w D a H) _ at u
  rw [test_expand w D a H (fun i => P i + R i)] at u
  have b := spectral_payoff ⟪D+t • B,M⟫ (joint J P) _ (residualCost V J S)
    (∑ j, ∑ i ∈ range p, svList (H j) i*d j i) K ⟪B,M⟫ t (reward M) (Real.sqrt p) ht
    (by rw [inner_add_left,real_inner_smul_left,add_sub_cancel_right];exact u)
    (sum_le_sum (s:=univ) fun j _ => by rw [←hd j]; exact row_trace _ _)
    (row_tangent M B unit) (reward_unit M unit).1 (reward_unit M unit).2
  rw [real_inner_smul_left,mul_div_assoc,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right b pos.le
end NNM
