import CutGeometry
open Unitary Matrix Real Finset MeasureTheory ProbabilityTheory
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

def closeCost (p g : ℝ) := g + 2*√p*√g

lemma test_near (A O B Q : Mat) (ho : Oᵀ*O=1) (hb : Bᵀ*B=1) (hq : Cut Q)
    {g : ℝ} (he : fsq (A-O) ≤ g) :
    |testG B (A*Q) - (B*Q).trace| ≤ closeCost (Fintype.card I) g := by
  let X := (A-O)*Q
  let Y := O*Q
  have hx : fsq X ≤ g := (hq.right _).trans he
  have hy : fsq Y ≤ (Fintype.card I : ℝ) :=
    (hq.right O).trans_eq (by rw [fsq,ho,trace_one])
  have hy1 : Yᵀ*Y = Q := by
    unfold Y
    rw [transpose_mul,hq.sym,Matrix.mul_assoc,← Matrix.mul_assoc Oᵀ,ho,one_mul,hq.idem]
  have hy2 : A*Q = X+Y := by simp [X,Y,sub_mul]
  have eq : testG B (A*Q) - (B*Q).trace =
      testG B X + (B*(Xᵀ*Y)).trace + (B*(Yᵀ*X)).trace := by
    rw [hy2]
    simp only [testG,transpose_add,add_mul,mul_add,trace_add,hy1]
    ring
  rw [eq]
  have h1 := (test_bound hb X Y).trans
    (mul_le_mul (sqrt_le_sqrt hx) (sqrt_le_sqrt hy) (sqrt_nonneg _) (sqrt_nonneg _))
  have h2 := (test_bound hb Y X).trans
    (mul_le_mul (sqrt_le_sqrt hy) (sqrt_le_sqrt hx) (sqrt_nonneg _) (sqrt_nonneg _))
  apply (abs_add_le _ _).trans
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((test_diag hb X).trans hx) h1)) h2).trans ?_
  unfold closeCost
  exact le_of_eq (by ring)

def nearFrame (X : Mat) (g : ℝ) :=
  ∃ O : Mat, Oᵀ*O=1 ∧ O*Oᵀ=1 ∧ fsq (X-O) ≤ g

lemma nearFrame.flip {X : Mat} {g : ℝ} (h : nearFrame X g) : nearFrame Xᵀ g := by
  obtain ⟨O,a,b,c⟩ := h
  exact ⟨Oᵀ,by rw [transpose_transpose,b],by rw [transpose_transpose,a],
    by rw [← transpose_sub,fsq_trans]; exact c⟩

def tested (A Z : Mat) (q : ℝ) :=
  ∀ Q B : Mat, Cut Q → Bᵀ*B=1 →
    |testG B (Z*Q) + (testG B (A*Q) - (B*Q).trace)| ≤ q

lemma tested_of_near {A Z : Mat} {g r : ℝ}
    (a : nearFrame (A+Z) g) (b : nearFrame (A-Z) r) :
    tested A Z ((closeCost (Fintype.card I) g + closeCost (Fintype.card I) r)/2) := by
  intro Q B hq hb
  obtain ⟨O,ho,_,he⟩ := a
  obtain ⟨U,hu,_,hf⟩ := b
  have h1 := abs_le.mp (test_near _ O B Q ho hb hq he)
  have h2 := abs_le.mp (test_near _ U B Q hu hb hq hf)
  have eq : testG B ((A+Z)*Q) + testG B ((A-Z)*Q) =
      2*(testG B (A*Q) + testG B (Z*Q)) := by
    simp only [testG,add_mul,sub_mul,transpose_add,transpose_sub,mul_add,mul_sub,
      trace_add,trace_sub]
    ring
  apply abs_le.mpr
  constructor <;> linarith

end
end Polar

#print axioms Polar.test_near
#print axioms Polar.nearFrame.flip
#print axioms Polar.tested_of_near
