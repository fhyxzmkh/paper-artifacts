import V8Math.BranchLipschitz

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def boundaryCount (r x : ℝ) :=
  (uIcc (1-x) 1).indicator (fun _ => (1:ℝ)) r +
  (uIcc (-1-x) (-1)).indicator (fun _ => (1:ℝ)) r

def pathBill (L K r x : ℝ) := (L+K*(2*|r|+|x|))*|x|

theorem boundaryCount_nonneg (r x : ℝ) : 0 ≤ boundaryCount r x := by
  unfold boundaryCount
  exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem cross_threshold {q r x : ℝ} (hq : q ∈ uIcc r (r+x)) :
    r ∈ uIcc (q-x) q := by
  rw [mem_uIcc] at hq ⊢
  rcases hq with h|h
  · exact Or.inl ⟨by linarith [h.2],h.1⟩
  · exact Or.inr ⟨h.2,by linarith [h.1]⟩

theorem crossing_count {q r x : ℝ} (hq : q ∈ uIcc r (r+x)) (he : |q| = 1) :
    1 ≤ boundaryCount r x := by
  have h := cross_threshold hq
  unfold boundaryCount
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h1|h1
  · subst q
    rw [indicator_of_mem h]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) _)
  · subst q
    rw [indicator_of_mem h]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem pathBill_add {q r x L K : ℝ} (hK : 0 ≤ K) (hq : q ∈ uIcc r (r+x)) :
    pathBill L K q (r+x-q) + pathBill L K r (q-r) ≤ pathBill L K r x := by
  have he : |r+x-q|+|q-r| = |x| := by
    rw [mem_uIcc] at hq
    rcases hq with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr h.1),
        abs_of_nonneg (by linarith [h.1,h.2] : 0 ≤ x)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr h.2),
        abs_of_nonpos (by linarith [h.1,h.2] : x ≤ 0)]
      ring
  have hq' : |q| ≤ |q-r|+|r| := by simpa using abs_sub_le q r 0
  unfold pathBill
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hq' (mul_nonneg hK (abs_nonneg (r+x-q)))]

def gateValue (f g : ℝ → ℝ) (q : ℝ) := if |q| ≤ 1 then f q else g q

theorem crossing_path {f g : ℝ → ℝ} {L K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hf : ∀ r x, |f (r+x)-f r| ≤ pathBill L K r x)
    (hg : ∀ r x, |g (r+x)-g r| ≤ pathBill L K r x)
    (hj : ∀ q, |q| = 1 → |f q-g q| ≤ J) (r x : ℝ) :
    |gateValue f g (r+x)-gateValue f g r| ≤ pathBill L K r x+J*boundaryCount r x := by
  have h0 := mul_nonneg hJ (boundaryCount_nonneg r x)
  have hh (u v : ℝ → ℝ) (hu : ∀ r x, |u (r+x)-u r| ≤ pathBill L K r x)
      (hv : ∀ r x, |v (r+x)-v r| ≤ pathBill L K r x)
      (huv : ∀ q, |q| = 1 → |u q-v q| ≤ J) (hc : (1:ℝ) ∈ uIcc |r| |r+x|) :
      |u (r+x)-v r| ≤ pathBill L K r x+J*boundaryCount r x := by
    obtain ⟨q,hq,hb⟩ := intermediate_value_uIcc continuous_abs.continuousOn hc
    have ha := hu q (r+x-q)
    have hd := hv r (q-r)
    rw [add_sub_cancel] at ha hd
    have hc' := le_mul_of_one_le_right hJ (crossing_count hq hb)
    have hm := abs_sub_le (u (r+x)) (u q) (v r)
    have hn := abs_sub_le (u q) (v q) (v r)
    linarith only [ha,hd,hm,hn,huv q hb,hc',pathBill_add hK (L := L) hq]
  unfold gateValue
  split_ifs with h1 h2 h3
  · exact (hf _ _).trans (le_add_of_nonneg_right h0)
  · exact hh f g hf hg hj (mem_uIcc.mpr (Or.inr ⟨h1,le_of_not_ge h2⟩))
  · exact hh g f hg hf (fun q hq => by rw [abs_sub_comm];exact hj q hq)
      (mem_uIcc.mpr (Or.inl ⟨h3,le_of_not_ge h1⟩))
  · exact (hg _ _).trans (le_add_of_nonneg_right h0)

end
end V8.RealModel
