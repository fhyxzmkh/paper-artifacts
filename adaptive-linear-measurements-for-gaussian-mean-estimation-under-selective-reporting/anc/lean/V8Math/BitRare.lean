import V8Math.ModerateBit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem affinity_linear {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    1-n*bitDistance p q ≤ (1-bitDistance p q/2)^(2*n) := by
  have ha : 0 ≤ 1-bitDistance p q/2 := by
    rw [← affinity_eq hp hq]
    unfold bitAffinity
    positivity
  have h := one_add_mul_le_pow (show -2 ≤ -(bitDistance p q/2) by linarith) (2*n)
  rw [← sub_eq_add_neg] at h
  push_cast at h
  exact le_trans (by linarith) h

namespace Encoder

def rareLoss (n : ℕ) (δ b : ℝ) := (δ/2)^2*(1-n*(Q (PrivateBit.root δ)^2/b))

variable {δ x y b : ℝ} {n : ℕ} {f : Encoder}

theorem pair_moderate (hr : f.Rising δ) (hd : δ ∈ Ioc (0:ℝ) 0.41) (hb : 0 < b)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hxy : y-x = δ)
    (hm : f.meanBit x ∈ Icc b (1-b) ∨ f.meanBit y ∈ Icc b (1-b)) (n : ℕ) :
    f.HardPair n (rareLoss n δ b) := by
  let p := f.upper x
  let q := f.lower y
  have hp : p ∈ Icc (0:ℝ) 1 := f.interval_valid x (right_mem_Icc.mpr (f.ordered x))
  have hq : q ∈ Icc (0:ℝ) 1 := f.interval_valid y (left_mem_Icc.mpr (f.ordered y))
  have h₁ : p < q := hr x hx y hy hxy.ge
  have h₂ : q-p ≤ Q (PrivateBit.root δ)/2 := by
    have h := f.nearby_gap (show x < y by linarith [hd.1]) (hxy.le.trans hd.2)
    rwa [hxy] at h
  have h₃ : bitDistance p q ≤ 2*(q-p)^2/(b/2) := by
    rcases hm with hm|hm
    · exact binomial_change (by positivity) (in_middle hm (f.upper_mem _)) hq
    · rw [bitDistance_symm,show (q-p)^2 = (p-q)^2 by ring]
      exact binomial_change (by positivity) (in_middle hm (f.lower_mem _)) hp
  have ht : bitDistance p q ≤ Q (PrivateBit.root δ)^2/b := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr h₁.le) h₂ 2
    refine h₃.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ b/2)).trans_eq ?_)
    ring
  refine ⟨x,hx,y,hy,p,f.upper_mem _,q,f.lower_mem _,?_⟩
  rw [bitBayesBound,hxy,rareLoss]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0:ℝ) ≤ n))).trans
    (affinity_linear hp hq n)) (sq_nonneg _)

theorem moderate (hr : f.Rising δ) (hd : δ ∈ Ioc (0:ℝ) 0.41) (hb : 0 < b)
    (hx : x ∈ Icc (-1:ℝ) 1) (hm : f.meanBit x ∈ Icc b (1-b)) (n : ℕ) :
    f.HardPair n (rareLoss n δ b) := by
  rcases le_total x 0 with h|h
  · exact pair_moderate hr hd hb hx (show x+δ ∈ Icc (-1:ℝ) 1 from
      ⟨by linarith [hx.1,hd.1],by linarith [hd.2]⟩) (by ring) (Or.inl hm) n
  · exact pair_moderate hr hd hb (show x-δ ∈ Icc (-1:ℝ) 1 from
      ⟨by linarith [hd.2],by linarith [hx.2,hd.1]⟩) hx (by ring) (Or.inr hm) n

theorem opposite_mean (f : Encoder) (x : ℝ) :
    f.rev.flip.meanBit x = 1-f.meanBit (-x) := by
  have he : ∀ g : Encoder, ∀ t : ℝ, g.meanBit t = (g.lower t + g.upper t)/2 := by
    intros
    unfold lower upper
    ring
  rw [he f.rev.flip,he f,(f.rev.flip_endpoints _).1,(f.rev.flip_endpoints _).2,
    (f.rev_endpoints _).1,(f.rev_endpoints _).2]
  ring

theorem extreme_means (hb : b ≤ 1/2)
    (h : ∀ x ∈ Icc (-1:ℝ) 1, f.meanBit x ∉ Icc b (1-b)) :
    (∀ x ∈ Icc (-1:ℝ) 1, f.meanBit x < b) ∨
    (∀ x ∈ Icc (-1:ℝ) 1, f.rev.flip.meanBit x < b) := by
  by_contra! he
  obtain ⟨⟨x,hx,ha⟩,⟨y,hy,hc⟩⟩ := he
  rw [opposite_mean] at hc
  have hn : -y ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hl : f.meanBit (-y) < b := lt_of_not_ge (fun h' => h _ hn ⟨h',by linarith⟩)
  obtain ⟨z,hz,eq⟩ := isPreconnected_Icc.intermediate_value hn hx
    f.mean_lipschitz.continuous.continuousOn (show b ∈ Icc _ _ from ⟨hl.le,ha⟩)
  exact h _ hz (by rw [eq];constructor <;> linarith)

end Encoder

end
end V8.RealModel
