import V8Math.TreeDepthSchedule

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 220000

namespace V8.RealModel
noncomputable section
namespace Search

private theorem exp_dominates_power {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (p : ℕ) (hp : 0 < p) :
    x^p * exp (-a*x) ≤ (2*(p:ℝ)/a)^p * exp (-a*x/2) := by
  let P : ℝ := p
  let β := a/(2*P)
  have hP : 0 < P := by
    dsimp [P]
    exact_mod_cast hp
  have hβ : 0 < β := div_pos ha (by positivity)
  have hB : x ≤ exp (β*x)/β := by
    rw [le_div_iff₀ hβ]
    have hh := add_one_le_exp (β*x)
    linarith only [hh]
  have hpow := pow_le_pow_left₀ hx hB p
  have hs : (exp (β*x)/β)^p = (2*P/a)^p * exp (a*x/2) := by
    have hInv : β⁻¹ = 2*P/a := by simp [β,inv_div]
    rw [div_eq_mul_inv,mul_pow,hInv,mul_comm,← exp_natCast_mul]
    congr 2
    dsimp [P,β]
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hpow (exp_pos (-a*x)).le
  rw [hs,mul_assoc,← exp_add,show a*x/2+(-a*x)=-a*x/2 by ring] at hmul
  exact hmul

def geometricTailFactor (a D : ℝ) : ℝ := exp (-a*D/2)/(1-exp (-a*D/2))

theorem geometricTailFactor_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (geometricTailFactor a) atTop (𝓝 0) := by
  have hlin : Tendsto (fun D : ℝ => a*D/2) atTop atTop :=
    (tendsto_id.const_mul_atTop ha).atTop_div_const (by norm_num)
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  have hh := h.div (h.const_sub 1) (by norm_num : (1:ℝ)-0 ≠ 0)
  change Tendsto (fun D : ℝ => exp (-(a*D/2))/(1-exp (-(a*D/2)))) atTop (𝓝 (0/(1-0))) at hh
  unfold geometricTailFactor
  simpa only [neg_div,neg_mul,sub_zero,zero_div] using hh

theorem level_power_exp_le {a D : ℝ} (ha : 0 < a) (hD : 0 < D)
    {p : ℕ} (hp : 0 < p) {r : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range r)
    {y : ℕ → ℝ} (hy : ∀ j ∈ s, (2:ℝ)^j*D ≤ y j) :
    (∑ j ∈ s, y j^p*exp (-a*y j)) ≤ (2*(p:ℝ)/a)^p * geometricTailFactor a D := by
  let q := exp (-a*D/2)
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by nlinarith only [mul_pos ha hD])
  have hsum : (∑ j ∈ Finset.range r, q^(j+1)) ≤ q/(1-q) := by
    simp_rw [pow_succ',← Finset.mul_sum]
    rw [geom_sum_eq hq1.ne]
    have hn := pow_nonneg hq0.le r
    have he : (q^r-1)/(q-1) = (1-q^r)/(1-q) := by
      rw [← neg_sub (q^r) 1,← neg_sub q 1,neg_div_neg_eq]
    rw [he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hq0.le (by linarith only [hn])) (sub_pos.mpr hq1).le
  have hpow : ∀ j : ℕ, (j:ℝ)+1 ≤ 2^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,show 0 ≤ (j:ℝ) by positivity]
  have hterm (j : ℕ) (hj : j ∈ s) : exp (-a*y j/2) ≤ q^(j+1) := by
    have hY := (mul_le_mul_of_nonneg_right (hpow j) hD.le).trans (hy j hj)
    dsimp [q]
    rw [← exp_natCast_mul]
    apply exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hY ha.le]
  have hm (j : ℕ) (hj : j ∈ s) : y j^p*exp (-a*y j) ≤ (2*(p:ℝ)/a)^p * q^(j+1) :=
    (exp_dominates_power ha ((by positivity : 0 ≤ (2:ℝ)^j*D).trans (hy j hj)) p hp).trans
      (mul_le_mul_of_nonneg_left (hterm j hj) (by positivity))
  calc
    _ ≤ ∑ j ∈ s, (2*(p:ℝ)/a)^p*q^(j+1) := Finset.sum_le_sum hm
    _ ≤ ∑ j ∈ Finset.range r, (2*(p:ℝ)/a)^p*q^(j+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

theorem level_schedule_error_bound {t γ D c : ℝ} (l r p : ℕ)
    (ht : 1 ≤ t) (hγ : 0 ≤ γ) (hD : 1 ≤ D) (hstart : 1 ≤ γ*D)
    (hp : 0 < p) (ha : 0 < c-(p:ℝ)*γ*log 2) :
    let a := treeInitialPower l t D
    let A := c-(p:ℝ)*γ*log 2
    let levels := (Finset.range r).filter fun j => treePowerAt t γ a j ≠ 0
    (∑ j ∈ levels, (treeLevelNodes t γ a (j+1):ℝ)^p *
        exp (-c*treeNodeScale t (treePowerAt t γ a j))) ≤
      (2*(p:ℝ)/A)^p * geometricTailFactor A D := by
  intro a A levels
  let y := fun j => treeNodeScale t (treePowerAt t γ a j)
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hA0 : 0 < A := ha
  by_cases haz : a = 0
  · have he : levels = ∅ := by
      ext j
      have hz : ∀ k : ℕ, treePowerAt t γ 0 k = 0 := by
        intro k
        exact Function.iterate_fixed (f := treeNextPower t γ) (Nat.zero_sub _) k
      simp [levels,haz,hz]
    rw [he,Finset.sum_empty]
    unfold geometricTailFactor
    have hE : exp (-A*D/2) ≤ 1 := (exp_le_one_iff).mpr (by nlinarith only [mul_pos hA0 hD0])
    exact mul_nonneg (by positivity) (div_nonneg (exp_pos _).le (sub_nonneg.mpr hE))
  have hb := (treeInitialPower_bounds l t D).1
  have hp2 : 1 < (2:ℝ)^a := one_lt_pow₀ (by norm_num) haz
  have hs : (2:ℝ)^a ≤ roundWeight l t/D := (le_max_iff.mp hb).resolve_left hp2.not_ge
  have hd := zero_lt_one.trans_le (depthAt_one l ht)
  rw [roundWeight,div_div,le_div_iff₀ (mul_pos hd hD0)] at hs
  have hsca : D ≤ treeNodeScale t a := by
    unfold treeNodeScale
    rw [le_div_iff₀ (by positivity)]
    exact (le_mul_of_one_le_right (by positivity) (depthAt_one l ht)).trans
      (by simpa only [mul_comm,mul_assoc,mul_left_comm] using hs)
  have hA (j : ℕ) (hj : j ∈ levels) : (2:ℝ)^j*D ≤ y j :=
    treeNodeScale_geometric hγ hsca hstart (Finset.mem_filter.mp hj).2
  have hb2 : (2:ℝ)^a ≤ t^2 := treeInitialPower_size_le l ht hD
  have hterm (j : ℕ) : (treeLevelNodes t γ a (j+1):ℝ)^p * exp (-c*y j) ≤
      y j^p*exp (-A*y j) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (treeLevelNodes t γ a (j+1):ℝ) by positivity)
      (treeLevelNodes_next_upper hγ hb2) p
    calc
      _ ≤ (y j*exp (γ*y j*log 2))^p*exp (-c*y j) :=
        mul_le_mul_of_nonneg_right hh (exp_pos _).le
      _ = _ := by
        rw [mul_pow,← exp_natCast_mul,mul_assoc,← exp_add]
        congr 2
        dsimp [A]
        ring
  apply (Finset.sum_le_sum (fun j _ => hterm j)).trans
  exact level_power_exp_le hA0 hD0 hp (Finset.filter_subset _ _) hA

theorem tree_error_sum_uniform {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ D₀ : ℝ, 16384 ≤ D₀ ∧ ∀ D ≥ D₀, ∀ {t : ℝ}, 1 ≤ t → ∀ l r : ℕ,
      let a := treeInitialPower l t D
      let levels := (Finset.range r).filter fun j => treePowerAt t (1/4096) a j ≠ 0
      (∑ j ∈ levels, (treeLevelNodes t (1/4096) a (j+1):ℝ)^6 *
        exp (-(1/256)*treeNodeScale t (treePowerAt t (1/4096) a j))) ≤ ζ := by
  let A := (1:ℝ)/256-(6:ℝ)*(1/4096)*log 2
  have hA : 0 < A := by dsimp [A]; linarith [log_two_lt_d9]
  have hlim := (geometricTailFactor_limit hA).const_mul ((12/A)^6)
  simp only [mul_zero] at hlim
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hζ))
  refine ⟨max 16384 D₀,le_max_left _ _,?_⟩
  intro D hD t ht l r a levels
  have hbig : 16384 ≤ D := (le_max_left _ _).trans hD
  have hh := level_schedule_error_bound (t:=t) (γ:=1/4096) (D:=D) (c:=1/256) l r 6
    ht (by norm_num) (by linarith) (by linarith) (by norm_num) hA
  apply hh.trans
  simpa only [A, Nat.cast_ofNat, show (2:ℝ)*6 = 12 by norm_num] using
    (hD₀ D ((le_max_right _ _).trans hD)).le

end Search
end
end V8.RealModel

