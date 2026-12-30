import Faces
import Paper.FeedbackSmoothing
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open Paper
namespace Positive
variable {T : ℕ}

def thinBit (p : ℝ) (r : Option Bool) (s : Option Bool) :=
  match r, s with
  | none, none => p
  | none, some _ => (1-p)/2
  | some b, _ => if s = some b then 1 else 0

lemma thin_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (r s : Option Bool) :
    0 ≤ thinBit p r s := by
  cases r <;> cases s <;> simp [thinBit,hp.1]
  all_goals try split_ifs
  all_goals linarith [hp.2]

lemma thin_mass (p : ℝ) (r : Option Bool) : ∑ s, thinBit p r s = 1 := by
  cases r <;> simp [thinBit,Fintype.sum_option]
  ring

lemma thin_bit_rec (p : ℝ) (r : Option Bool) (b : Bool) :
    ∑ s, thinBit p r s * completionBitMass s b = completionBitMass r b := by
  cases r with
  | none => cases b <;> norm_num [Fintype.sum_option,Fintype.sum_bool,completionBitMass,thinBit] <;> ring
  | some v => simp [thinBit,ite_mul]

def thin (p : Fin T → ℝ) (r s : ResidualRow T) := ∏ i, thinBit (p i) (r i) (s i)

lemma thin_total (p : Fin T → ℝ) (r : ResidualRow T) :
    ∑ s, thin p r s = 1 := by
  unfold thin; rw [← Fintype.prod_sum];simp only [thin_mass,Finset.prod_const_one]

lemma thin_rec (p : Fin T → ℝ) (r : ResidualRow T) (x : Row T) :
    ∑ s, thin p r s * completionRowMass s x = completionRowMass r x := by
  simp only [thin,completionRowMass,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i s => thinBit (p i) (r i) s * completionBitMass s (x i))]
  simp only [thin_bit_rec]

lemma thin_marg (p : Fin T → ℝ) (r : ResidualRow T) (t : Fin T) :
    ∑ s, (if s t = none then thin p r s else 0) = if r t = none then p t else 0 := by
  let G (i : Fin T) (s : Option Bool) := thinBit (p i) (r i) s *
    (if i=t then (if s=none then (1:ℝ) else 0) else 1)
  have e (s : ResidualRow T) : (if s t = none then thin p r s else 0) = ∏ i, G i (s i) := by
    simp only [G,Finset.prod_mul_distrib,Fintype.prod_ite_eq',thin]
    simp only [mul_ite,mul_one,mul_zero]
  simp_rw [e]
  rw [← Fintype.prod_sum G]
  have g (i : Fin T) : (∑ s, G i s) = if i=t then thinBit (p i) (r i) none else 1 := by
    by_cases h : i=t
    · simp [G,h,mul_ite]
    · simp only [G,ite_eq_right h,mul_one,thin_mass]
  simp only [g,Fintype.prod_ite_eq']
  cases r t <;> simp [thinBit]

theorem auxiliary {I : Type} [Fintype I] (q : MaskLaw T) (w : I → ℝ) (r : I → ResidualRow T)
    (hn : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) {β : ℝ} (hb : 0 < β)
    (hf : ∀ t, β ≤ ∑ i, if r i t = none then w i else 0)
    (hr : ∀ x, ∑ i, w i * completionRowMass (r i) x = q.weight x) :
    Nonempty (FairAuxOf q β) := by
  let a (t : Fin T) := ∑ i, if r i t = none then w i else 0
  let p (t : Fin T) := β / a t
  have ha (t : Fin T) : 0 < a t := hb.trans_le (hf t)
  have hp (t : Fin T) : p t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hb.le (ha t).le,(div_le_one (ha t)).mpr (hf t)⟩
  refine ⟨⟨fun s => ∑ i, w i * thin p (r i) s,?_,?_,?_,?_⟩⟩
  · exact fun s => Finset.sum_nonneg fun i _ => mul_nonneg (hn i)
      (Finset.prod_nonneg fun t _ => thin_nonneg (hp t) _ _)
  · rw [Finset.sum_comm];simp only [← Finset.mul_sum,thin_total,mul_one,hm]
  · intro t
    have e (s : ResidualRow T) :
        (if s t = none then ∑ i, w i * thin p (r i) s else 0) =
        ∑ i, w i * (if s t = none then thin p (r i) s else 0) := by
      split <;> simp
    simp_rw [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,thin_marg]
    simp only [mul_ite,mul_zero]
    have h : a t * p t = β := mul_div_cancel₀ _ (ha t).ne'
    unfold a at h
    simpa only [Finset.sum_mul,ite_mul,zero_mul] using h
  · intro x
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc,← Finset.mul_sum,thin_rec,hr]

#print axioms auxiliary
end Positive
