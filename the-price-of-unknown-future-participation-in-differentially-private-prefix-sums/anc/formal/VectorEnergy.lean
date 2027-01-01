import Quadratic
open Finset Real
noncomputable section
namespace Roster.Oracle
open Scan Draw Noise
variable {T n m w r K : ℕ} {σ ι : Type}

def OneOK (s : Finset (Fin T)) (B : Mat T) : Prop :=
  ∀ (d : ℕ) (z : Fin d → Fin T → ℝ),
  (∀ t, ∑ k, (z k t)^2 ≤ 1) →
  ∃ v : Fin d → Vec T, (∀ k, applyM B (v k) =
    fun j => ∑ t ∈ s, z k t * step T t.val j) ∧
    ∑ k, dot (v k) (applyM B (v k)) ≤ 1

def VectorOK (L : Layout σ T m w) (B : Mat T) : Prop :=
  ∀ u, OneOK (support L u) B

theorem scalar {L : Layout σ T m w} {A : Noise T} (pd : Positive A.mat)
    (h : VectorOK L A.mat) : PrivateRows L A.mat := by
  refine ⟨A.sym,pd,?_⟩
  intro u z hz
  obtain ⟨v,eq,cap⟩ := h u 1 (fun _ => z) (by
    intro t
    simpa using (sq_le_one_iff_abs_le_one _).mpr (hz t))
  rw [Fin.sum_univ_one,eq] at cap
  exact ⟨v 0,eq 0,cap⟩

theorem weighted (s : Finset ι) (f : ι → Fin T) (W : ι → ℝ)
    (pos : ∀ i, 0 < W i) {B : Mat T} (pd : Positive B)
    (dual : ∀ x : Vec T, ∑ i ∈ s, (dot (step T (f i).val) x)^2 / W i ≤ form B x)
    (z : Fin T → ℝ) :
    ∃ v : Vec T, applyM B v = (fun j => ∑ i ∈ s, z (f i) * step T (f i).val j) ∧
      dot v (applyM B v) ≤ ∑ i ∈ s, W i * (z (f i))^2 := by
  let y : Vec T := fun j => ∑ i ∈ s, z (f i) * step T (f i).val j
  have nn := sum_nonneg (s := s) (fun i _ => mul_nonneg (pos i).le (sq_nonneg (z (f i))))
  suffices h : ∀ x : Vec T, (dot y x)^2 ≤ (∑ i ∈ s, W i * (z (f i))^2)*form B x by
    obtain ⟨v,e,hv⟩ := recover pd y nn h
    exact ⟨v,e,by rwa [e]⟩
  intro x
  let g := fun i => dot (step T (f i).val) x
  have e : dot y x = ∑ i ∈ s, (√(W i)*z (f i))*(g i/√(W i)) := by
    unfold dot y
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hp := (Real.sqrt_pos.mpr (pos i)).ne'
    rw [show (√(W i)*z (f i))*(g i/√(W i))=z (f i)*g i by field_simp]
    simp only [g,dot,mul_sum,mul_assoc]
  rw [e]
  apply (sum_mul_sq_le_sq_mul_sq s (fun i => √(W i)*z (f i)) (fun i => g i/√(W i))).trans
  simp only [mul_pow,div_pow,Real.sq_sqrt (pos _).le]
  exact mul_le_mul_of_nonneg_left (dual x) nn

theorem bundle (s : Finset ι) (f : ι → Fin T) (inj : Set.InjOn f ↑s)
    (W : ι → ℝ) (pos : ∀ i, 0 < W i) (cap : ∑ i ∈ s, W i ≤ 1)
    {B : Mat T} (pd : Positive B)
    (dual : ∀ x : Vec T, ∑ i ∈ s, (dot (step T (f i).val) x)^2 / W i ≤ form B x) :
    OneOK (s.image f) B := by
  intro d z hz
  choose v e h using fun k => weighted s f W pos pd dual (z k)
  refine ⟨v,?_,(sum_le_sum (fun k _ => h k)).trans ?_⟩
  · intro k
    rw [e]
    funext j
    rw [sum_image inj]
  · rw [sum_comm]
    apply le_trans _ cap
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (pos i).le (hz _)

theorem single {B : Mat T} (pd : Positive B) (s : Finset (Fin T)) (hs : s.card ≤ 1)
    (dual : ∀ (t : Fin T) (x : Vec T), (dot (step T t.val) x)^2 ≤ form B x) :
    OneOK s B := by
  have h := bundle s id (fun _ _ _ _ e => e) (fun _ => 1) (by simp)
    (by simpa using (show (↑s.card : ℝ) ≤ 1 by exact_mod_cast hs)) pd
  rw [image_id] at h
  apply h
  intro x
  by_cases e : s = ∅
  · simp only [e,sum_empty]
    by_cases hx : x = 0
    · simp [form,dot,hx]
    exact (pd x hx).le
  obtain ⟨i,hi⟩ := card_eq_one.mp (show s.card = 1 from
    le_antisymm hs (card_pos.mpr (ne_empty_iff_nonempty.mp e)))
  simpa [hi] using dual i x

#print axioms bundle
#print axioms scalar
end Roster.Oracle
