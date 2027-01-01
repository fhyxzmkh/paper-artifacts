import WidthMetric
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {k n : ℕ} {E : Type} [Fintype E]

theorem wc_pos : 0 < widthConst := Real.sqrt_pos_of_pos (by positivity)

theorem entropy (_hk : 0 < k) :
    Real.log (Fintype.card (Perm k)) ≤ k * Real.log k := by
  unfold Perm
  rw [Fintype.card_perm,Fintype.card_fin]
  have h : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hp := Nat.factorial_pos k
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h

theorem width_finite (idx : E ≃ Fin n) {l r : E → Fin k} (hs : Simple l r) (hk : 0 < k)
    (Z : Cube n → ℝ) (hZ : ∀ x, ∃ p : Perm k, Z x ≤ ∑ i, signBit x i * widths idx l r p i)
    {d : ℝ} (hd : 1 < d) :
    (𝔼 x, Z x) ≤ (8*d/Real.log d)*(k * Real.log k) +
      d*(k*(widthConst * Real.sqrt (k+3))) := by
  let m := k/2+1
  have hm : k ≤ 2*m := by unfold m;omega
  have hu : (2:ℝ)*m+1 ≤ k+3 := by exact_mod_cast (show 2*m+1 ≤ k+3 by unfold m;omega)
  have hd0 : 0 < d := by linarith
  have hlog := Real.log_pos hd
  let β := Real.log d / (8*d)
  have hb : 0 < β := by unfold β;positivity
  have h := finite_width (r := ranks) (w := widths idx l r) (m := m)
    (fun p i => projected_abs _ _ _) (fun p v => (p v).isLt.le.trans hm) (by unfold m;omega)
    (metric_ok idx hs hk hm) Z hZ (d := d) (L := Real.log d/2)
    (by rw [mul_div_cancel₀ _ (by norm_num),Real.exp_log hd0]) hd.le hb
    (by unfold β;field_simp;linarith)
  apply le_of_mul_le_mul_left _ hb
  apply h.trans
  rw [mul_add,← mul_assoc β,show β*(8*d/Real.log d)=1 by unfold β;field_simp,one_mul,
    ← mul_assoc β d]
  apply add_le_add (entropy hk)
  have := wc_pos
  gcongr

theorem log_sqrt_bound {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hx))
  rw [Real.log_sqrt (Real.sqrt_nonneg _),Real.log_sqrt hx.le] at h
  linarith

theorem asympt_gap {b : ℝ} (hb : widthConst < b) :
    ∃ d : ℝ, 1 < d ∧ ∀ᶠ x : ℝ in atTop,
      (8*d/Real.log d)*(x * Real.log x) + d*(x*(widthConst * Real.sqrt (x+3))) ≤
      b*(x*Real.sqrt x) := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show 1 < b / widthConst by
    rw [lt_div_iff₀ wc_pos]; simpa)
  have hgap := sub_pos.mpr ((lt_div_iff₀ wc_pos).mp hd')
  have hd0 : 0 < d := by linarith
  have hl := Real.log_pos hd
  let A := 8*d/Real.log d
  have hA : 0 < A := by unfold A;positivity
  let c := d*widthConst
  have hc : 0 < c := mul_pos hd0 wc_pos
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  refine ⟨d,hd,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop ((4*A+2*c)/(b-c))),
    ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℝ)] with x h h1 hx
  let t := Real.sqrt (Real.sqrt x)
  change (4*A+2*c)/(b-c) ≤ t at h
  change 1 ≤ t at h1
  have h2 : 4*A+2*c ≤ t*(b-c) := (div_le_iff₀ hgap).mp h
  have h3 : Real.sqrt (x+3) ≤ Real.sqrt x + 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx.le,Real.sqrt_nonneg x]
  have he : t^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h4 : A*Real.log x + c*Real.sqrt (x+3) ≤ b*Real.sqrt x := by
    have hlog : Real.log x ≤ 4*t := log_sqrt_bound hx
    have hh := mul_le_mul_of_nonneg_right h2 (show 0 ≤ t by linarith)
    rw [show t*(b-c)*t = (b-c)*Real.sqrt x by rw [← he];ring] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left h1 hc.le,
      mul_le_mul_of_nonneg_left hlog hA.le,mul_le_mul_of_nonneg_left h3 hc.le]
  unfold A c at h4
  linarith only [mul_le_mul_of_nonneg_left h4 hx.le]

theorem projection_width {b : ℝ} (hb : widthConst < b) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {E : Type} [Fintype E] (idx : E ≃ Fin n)
      {l r : E → Fin k}, Simple l r →
      ∀ Z : Cube n → ℝ, (∀ x, ∃ p : Perm k, Z x ≤ ∑ i, signBit x i * widths idx l r p i) →
      (𝔼 x, Z x) ≤ b*(k*Real.sqrt k) := by
  obtain ⟨d,hd,ht⟩ := asympt_gap hb
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht] with k hk hu
  intro n E _ idx l r hs Z hZ
  exact (width_finite idx hs hk Z hZ hd).trans hu

#print axioms projection_width

end Wd
end Certificate