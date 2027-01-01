import CertificateRows
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]

variable {κ : Type} [Fintype κ]

def spectrumWitness (X : Rows p E) (s : ℕ → ℝ) : Prop :=
  Antitone s ∧ s p = 0 ∧ ∃ (u : ℕ → EuclideanSpace ℝ (Fin p)) (v : ℕ → E),
    frame p u ∧ frame p v ∧ X = series p s u v rankRow

omit [FiniteDimensional ℝ E] in
lemma test_support (X Y : Rows p E) (s d : ℕ → ℝ)
    (hs : spectrumWitness X s) (hd : spectrumWitness Y d) :
    ⟪X,Y⟫ ≤ ∑ i ∈ range p, s i*d i := by
  obtain ⟨as,zs,u,v,hu,hv,rfl⟩ := hs
  obtain ⟨ad,zd,x,y,hx,hy,rfl⟩ := hd
  exact frame_trace p s d u x v y hu hx hv hy as ad zs zd rankRow rankRow_inner

def residualCost (V J : Fin n → Rows p E) (S : Submodule ℝ (Rows p E)) :=
  reward (weightedRows (leftBasis (stack V)) (lengths (stack V))
    (stack (fun i => J i - S.starProjection (J i))))

-- V can be any reference realization of the residual Gram. All compatible R use the same bound.
theorem spectral_certificate (P V R : Fin n → Rows p E)
    (S : Submodule ℝ (Rows p E)) (orth : ∀ i, R i ∈ Sᗮ) (gram : SameGram V R)
    (w : Fin n → ℝ) (D B : Rows p E) (a : κ → Fin n → ℝ) (H : κ → Rows p E)
    (s d : κ → ℕ → ℝ)
    (hs : ∀ j, spectrumWitness (H j) (s j))
    (hd : ∀ j, spectrumWitness (combine (a j) (fun i => P i+R i)) (d j))
    (unit : ‖combine w (fun i => P i+R i)‖ = 1)
    (t r : ℝ) (ht : 0 ≤ t) (pos : 0 < r) (ub : ∀ i, lengths (D+t • B) i ≤ r) :
    let M := combine w (fun i => P i+R i)
    let J := testRows w D a H
    let K := Real.sqrt ((p:ℝ)+2*reward B+‖B‖^2)
    let z := joint J P - residualCost V J S - (∑ j, ∑ i ∈ range p, s j i*d j i) - t*K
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
    (∑ j, ∑ i ∈ range p, s j i*d j i) K ⟪B,M⟫ t (reward M) (Real.sqrt p) ht
    (by rw [inner_add_left,real_inner_smul_left,add_sub_cancel_right];exact u)
    (sum_le_sum (s:=univ) fun j _ => test_support _ _ _ _ (hs j) (hd j))
    (row_tangent M B unit) (reward_unit M unit).1 (reward_unit M unit).2
  rw [real_inner_smul_left,mul_div_assoc,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right b pos.le
end NNM
