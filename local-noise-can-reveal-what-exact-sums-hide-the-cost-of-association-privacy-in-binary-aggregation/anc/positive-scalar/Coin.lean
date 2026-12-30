import Paper.SharpBoundedFinite
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Paper Paper.ScalarRisk
namespace Comparison
variable {Ω : Type} [Fintype Ω]

def law (b z : Ω → ℝ) (θ : ℝ) (y : Ω) := b y + θ * z y

/-- A finite linear experiment. The inequality bounds its Fisher information,
including outcomes of zero mass. The certificate may depend on the parameter. -/
structure Envelope (b z : Ω → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  small : m ≤ 1
  mass : ∑ y, b y = 1
  center : ∑ y, z y = 0
  nonneg : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, ∀ y, 0 ≤ law b z θ y
  info : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, ∃ i : Ω → ℝ, (∀ y, 0 ≤ i y) ∧
    (∀ y, z y ^ 2 ≤ law b z θ y * i y) ∧ ∑ y, i y ≤ m ^ 2

variable {b z : Ω → ℝ} {m : ℝ}

lemma law_mass (h : Envelope b z m) (θ : ℝ) : ∑ y, law b z θ y = 1 := by
  simp only [law,Finset.sum_add_distrib,← Finset.mul_sum,h.mass,h.center,mul_zero,add_zero]

lemma coin_ok (h : Envelope b z m) {θ : ℝ} (ht : θ ∈ Set.Icc (-1 : ℝ) 1) :
    m*θ ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  rw [abs_mul,abs_of_pos h.pos]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) h.pos.le).trans
    ((mul_one _).le.trans h.small)

lemma coin_nonneg (h : Envelope b z m) {θ : ℝ} (ht : θ ∈ Set.Icc (-1 : ℝ) 1) (j : Bool) :
    0 ≤ transition (m*θ) true j := by
  have he := coin_ok h ht
  unfold transition
  split <;> linarith [he.1,he.2]

lemma variance_bound (h : Envelope b z m) {θ : ℝ} (ht : θ ∈ Set.Icc (-1 : ℝ) 1) (v : Ω → ℝ) :
    ((∑ y, z y * v y) / m)^2 ≤ ∑ y, law b z θ y * (v y)^2 := by
  obtain ⟨i, hi, hz, hs⟩ := h.info θ ht
  have e := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := Finset.univ) (f := fun y => law b z θ y * (v y)^2) (g := i)
    (r := fun y => z y * v y)
    (fun y _ => mul_nonneg (h.nonneg θ ht y) (sq_nonneg _)) (fun y _ => hi y)
    (fun y _ => by rw [mul_pow,mul_right_comm];exact mul_le_mul_of_nonneg_right (hz y) (sq_nonneg _))
  rw [div_pow,div_le_iff₀ (pow_pos h.pos 2)]
  exact e.trans (mul_le_mul_of_nonneg_left hs
    (Finset.sum_nonneg fun y _ => mul_nonneg (h.nonneg θ ht y) (sq_nonneg _)))

/-- A single bit with mean m*θ dominates the experiment for squared error.
The same decision works for all θ. -/
theorem coin (h : Envelope b z m) (d : Ω → ℝ) :
    ∃ f : Bool → ℝ, ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      ∑ j, transition (m*θ) true j * (f j - θ)^2 ≤
      ∑ y, law b z θ y * (d y - θ)^2 := by
  let a := ∑ y, b y * d y
  let c := ∑ y, z y * d y
  let v (y : Ω) := d y - a
  refine ⟨fun j => a + sign j * (c/m),?_⟩
  intro θ ht
  have ev : ∑ y, z y * v y = c := by
    simp only [v,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.center,zero_mul,sub_zero,c]
  have mean : ∑ y, law b z θ y * v y = θ*c := by
    have e : ∑ y, b y * v y = 0 := by
      simp only [v,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.mass,one_mul,a,sub_self]
    simp only [law,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,e,ev,zero_add]
  have e (y : Ω) : law b z θ y * (d y - θ)^2 =
      law b z θ y * v y ^ 2 + (2*(a-θ)) * (law b z θ y * v y) +
      (a-θ)^2 * law b z θ y := by unfold v;ring
  have g := variance_bound h ht v
  rw [ev] at g
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mean,law_mass h]
  refine le_trans ?_ (add_le_add (add_le_add g le_rfl) le_rfl)
  apply le_of_eq
  simp only [Fintype.sum_bool,transition,sign]
  norm_num
  have hm := h.pos
  field_simp
  ring

#print axioms coin
end Comparison
