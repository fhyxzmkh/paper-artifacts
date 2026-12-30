import Paper.FeedbackSmoothing
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Paper
namespace Positive
variable {m T : ℕ} {β : ℝ}

def cost (q p : MaskLaw T) (m : ℕ) (β : ℝ) :=
  Real.sqrt (∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
    (walshGap q p I)^2 * ((1 + m * β / 2)⁻¹)^I.card)/2

lemma good (q p : MaskLaw T) (hb : 0 ≤ β) (c : Fin T → Fin (m+1))
    (hc : ∀ t, (m:ℝ) * β / 2 ≤ (c t).val) :
    Real.sqrt (latentWalshEnergy q p c) / 2 ≤ cost q p m β := by
  unfold cost latentWalshEnergy
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Finset.sum_le_sum ?_)) (by norm_num)
  intro I _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun t _ => by positivity)
  intro t _
  exact inv_anti₀ (by positivity) (by linarith [hc t])

def bad (m : ℕ) (β : ℝ) (j : Fin (m+1)) : ℝ :=
  if (j.val:ℝ) < (m:ℝ)*β/2 then 1 else 0

lemma tail {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (c : Ω → Fin (m+1))
    (hb : β ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ j, ∑ v, (if c v = j then w v else 0) = ScalarRisk.binomialCountMass m β j.val) :
    ∑ v, w v * bad m β (c v) ≤ Real.exp (-(m*β)/12) := by
  have e (v : Ω) : w v * bad m β (c v) =
      ∑ j, (if c v = j then w v else 0) * bad m β j := by
    simp [ite_mul]
  simp_rw [e]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,h]
  refine le_trans (le_of_eq ?_) (ScalarRisk.binomialLowerTail_le_exp m hb)
  rw [ScalarRisk.binomialLowerTail,← Fin.sum_univ_eq_sum_range]
  simp only [bad,mul_ite,mul_one,mul_zero]

theorem truncate_mixture {Ω Z : Type} [Fintype Ω] [Fintype Z]
    (q p : MaskLaw T) (hb : β ∈ Set.Icc (0:ℝ) 1)
    (w : Ω → ℝ) (hw : ∀ v, 0 ≤ w v) (hm : ∑ v, w v = 1)
    (c : Ω → Fin T → Fin (m+1)) (A B : Ω → Z → ℝ)
    (hbin : ∀ t j, ∑ v, (if c v t = j then w v else 0) = ScalarRisk.binomialCountMass m β j.val)
    (hloc : ∀ v, TV (A v) (B v) ≤ Real.sqrt (latentWalshEnergy q p (c v))/2)
    (htv : ∀ v, TV (A v) (B v) ≤ 1) :
    TV (fun z => ∑ v, w v * A v z) (fun z => ∑ v, w v * B v z) ≤
       cost q p m β + T * Real.exp (-(m*β)/12) := by
  have step (v : Ω) : TV (A v) (B v) ≤ cost q p m β + ∑ t, bad m β (c v t) := by
    have b (t : Fin T) : 0 ≤ bad m β (c v t) := by unfold bad;split <;> norm_num
    by_cases hh : ∀ t, ↑m * β / 2 ≤ (c v t).val
    · exact le_add_of_le_of_nonneg ((hloc v).trans (good q p hb.1 _ hh))
        (Finset.sum_nonneg fun t _ => b t)
    push Not at hh
    obtain ⟨t,ht⟩ := hh
    apply (htv v).trans
    apply le_add_of_nonneg_of_le (by unfold cost;positivity)
    exact (show 1 ≤ bad m β (c v t) by simp [bad,ht]).trans
      (Finset.single_le_sum (fun i _ => b i) (Finset.mem_univ t))
  refine (TV_mixture_le w hw A B).trans ((Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (step v) (hw v)).trans ?_)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hm,one_mul]
  apply add_le_add le_rfl
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (s:=Finset.univ) fun t _ => tail w (fun v => c v t) hb
    (hbin t)).trans_eq (by simp)

#print axioms truncate_mixture
end Positive
