import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
open Matrix Finset
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

structure Proj (Q : Mat) : Prop where
  symm : Qᵀ = Q
  idem : Q * Q = Q

omit [DecidableEq I] in
lemma diag_range {Q : Mat} (h : Proj Q) (i : I) : Q i i ∈ Set.Icc (0:ℝ) 1 := by
  have he : ∑ j, (Q i j)^2 = Q i i := by
    have e := congrArg (fun A : Mat => A i i) (show Q * Qᵀ = Q by rw [h.symm,h.idem])
    simpa [Matrix.mul_apply,sq] using e
  have hg := single_le_sum (f:=fun j => (Q i j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [he] at hg
  exact ⟨(sq_nonneg _).trans hg,by nlinarith⟩

lemma rotate_proj {Q U : Mat} (h : Proj Q) (hu : U * Uᵀ = 1) : Proj (Uᵀ*Q*U) := by
  constructor
  · simp [h.symm,Matrix.mul_assoc]
  · calc
      _ = Uᵀ*(Q*(U*Uᵀ)*Q)*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.mul_one,h.idem]

lemma diag_pair (b : I → ℝ) (Q : Mat) :
    (diagonal b * Q).trace = ∑ i, b i * Q i i := by
  simp [Matrix.trace]

theorem trace_dual_proj {P Q U : Mat} (hp : Proj P) (hq : Proj Q)
    (hu : U * Uᵀ = 1) (d : I → ℝ) :
    ((U * diagonal d * Uᵀ) * (Q-P)).trace ≤ ∑ i, |d i| := by
  have e : ((U * diagonal d * Uᵀ) * (Q-P)).trace =
      (diagonal d * (Uᵀ*Q*U-Uᵀ*P*U)).trace := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm U]
    simp only [Matrix.mul_assoc,mul_sub,sub_mul]
  rw [e,diag_pair]
  apply sum_le_sum
  intro i _
  have h1 := diag_range (rotate_proj hp hu) i
  have h2 := diag_range (rotate_proj hq hu) i
  rw [Matrix.sub_apply]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩)

def Selects (b r : I → ℝ) (c : ℝ) : Prop :=
  ∀ i, (r i = 0 ∧ b i ≤ c) ∨ (r i = 1 ∧ c ≤ b i)

lemma selected_proj {b r : I → ℝ} {c : ℝ} (sel : Selects b r c) : Proj (diagonal r) := by
  constructor
  · simp
  · rw [diagonal_mul_diagonal]
    congr 1
    ext i
    rcases sel i with h|h <;> simp [h.1]

omit [Fintype I] [DecidableEq I] in
lemma window_cost {b r q c η : ℝ}
    (sel : (r = 0 ∧ b ≤ c) ∨ (r = 1 ∧ c ≤ b))
    (hq : q ∈ Set.Icc (0:ℝ) 1) (he : 0 < η) :
    η * (r+q-2*r*q) ≤ (b-c)*(r-q) + η * (if |b-c| < η then 1 else 0) := by
  rcases sel with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    split <;> nlinarith [hq.1,hq.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    split <;> nlinarith [hq.1,hq.2]

def gapSq (P Q : Mat) := ((P-Q)ᵀ * (P-Q)).trace

omit [DecidableEq I] in
lemma gap_expand {P Q : Mat} (hp : Proj P) (hq : Proj Q) :
    gapSq P Q = P.trace + Q.trace - 2 * (P*Q).trace := by
  rw [gapSq,transpose_sub,hp.symm,hq.symm,sub_mul,mul_sub,mul_sub,hp.idem,hq.idem,
    trace_sub,trace_sub,trace_sub,trace_mul_comm Q P]
  ring

/-- Only the reference spectrum needs a cutoff. The competitor is any
equal-rank projection beating the reference for the perturbed objective. -/
theorem projector_window {b r : I → ℝ} {c η : ℝ} (sel : Selects b r c)
    (he : 0 < η) {Q U : Mat} (hq : Proj Q) (hu : U * Uᵀ = 1)
    (d : I → ℝ) (rank : (diagonal r).trace = Q.trace)
    (wins : ((diagonal b + U*diagonal d*Uᵀ)*diagonal r).trace ≤
      ((diagonal b + U*diagonal d*Uᵀ)*Q).trace) :
    η * gapSq (diagonal r) Q ≤ (∑ i, |d i|) +
      η * ∑ i, (if |b i-c| < η then (1:ℝ) else 0) := by
  have hp := selected_proj sel
  have dual := trace_dual_proj hp hq hu d
  rw [mul_sub,trace_sub] at dual
  rw [add_mul,add_mul,trace_add,trace_add] at wins
  have bound : (diagonal b * diagonal r).trace - (diagonal b * Q).trace ≤ ∑ i, |d i| :=
    by linarith only [wins,dual]
  rw [diag_pair,diag_pair] at bound
  simp only [diagonal_apply_eq] at bound
  have hr : ∑ i, r i = ∑ i, Q i i := by simpa [Matrix.trace] using rank
  rw [gap_expand hp hq,diag_pair]
  have h := sum_le_sum (s:=univ) (fun i _ =>
    window_cost (sel i) (diag_range hq i) he)
  have ident (i : I) : (b i-c)*(r i-Q i i) =
      (b i*r i-b i*Q i i)-c*(r i-Q i i) := by ring
  simp only [ident, sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_assoc] at h
  simp only [Matrix.trace,diag_apply,diagonal_apply_eq]
  rw [hr] at h ⊢
  linarith only [h,bound]

lemma ky_fan_diag {b r : I → ℝ} {c : ℝ} (sel : Selects b r c)
    {Q : Mat} (hq : Proj Q) (rank : (diagonal r).trace = Q.trace) :
    (diagonal b * Q).trace ≤ (diagonal b * diagonal r).trace := by
  have h : ∑ i, (b i * Q i i + c * r i) ≤ ∑ i, (b i * r i + c * Q i i) := by
    apply sum_le_sum
    intro i _
    have hr := diag_range hq i
    rcases sel i with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h] <;> nlinarith [hr.1,hr.2]
  have hr : ∑ i, r i = ∑ i, Q i i := by simpa [Matrix.trace] using rank
  rw [diag_pair,diag_pair]
  simp only [diagonal_apply_eq]
  simp only [sum_add_distrib, ← mul_sum,hr] at h
  exact le_of_add_le_add_right h

omit [DecidableEq I] in
lemma conjugate_trace (A B V : Mat) :
    (V* A * Vᵀ * B).trace = (A * (Vᵀ * B * V)).trace := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm V]
  simp only [Matrix.mul_assoc]

lemma top_wins {a s : I → ℝ} {c : ℝ} (sel : Selects a s c)
    {P V : Mat} (hp : Proj P) (hv : V*Vᵀ = 1) (hv' : Vᵀ*V = 1)
    (rank : P.trace = (V * diagonal s * Vᵀ).trace) :
    (V * diagonal a * Vᵀ * P).trace ≤
      (V * diagonal a * Vᵀ * (V * diagonal s * Vᵀ)).trace := by
  rw [conjugate_trace,conjugate_trace]
  have he : Vᵀ * (V * diagonal s * Vᵀ) * V = diagonal s := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hv',Matrix.one_mul,Matrix.mul_assoc,hv',Matrix.mul_one]
  rw [he]
  apply ky_fan_diag sel (rotate_proj hp hv)
  rw [trace_mul_cycle,hv,Matrix.one_mul,rank,trace_mul_cycle,hv',Matrix.one_mul]

theorem selected_stability {a b r s : I → ℝ} {c e η : ℝ}
    (ref : Selects b r c) (alt : Selects a s e) (he : 0 < η)
    {U V : Mat} (hu : U*Uᵀ = 1) (hv : V*Vᵀ = 1) (hv' : Vᵀ*V = 1)
    (d : I → ℝ)
    (dec : diagonal b + U * diagonal d * Uᵀ = V * diagonal a * Vᵀ)
    (rank : (diagonal r).trace = (V * diagonal s * Vᵀ).trace) :
    η * gapSq (diagonal r) (V * diagonal s * Vᵀ) ≤ (∑ i, |d i|) +
      η * ∑ i, (if |b i-c| < η then (1:ℝ) else 0) := by
  have hq : Proj (V * diagonal s * Vᵀ) := by
    simpa only [transpose_transpose] using
      rotate_proj (selected_proj alt) (U:=Vᵀ) (by rw [transpose_transpose,hv'])
  apply projector_window ref he hq hu d rank
  rw [dec]
  exact top_wins alt (selected_proj ref) hv hv' rank

end
end Polar

#print axioms Polar.diag_range
#print axioms Polar.rotate_proj
#print axioms Polar.diag_pair
#print axioms Polar.trace_dual_proj
#print axioms Polar.selected_proj
#print axioms Polar.window_cost
#print axioms Polar.gap_expand
#print axioms Polar.projector_window
#print axioms Polar.ky_fan_diag
#print axioms Polar.conjugate_trace
#print axioms Polar.top_wins
#print axioms Polar.selected_stability
