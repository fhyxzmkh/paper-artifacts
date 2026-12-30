import SharpCore

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

/-- Under a fixed density floor the construction reaches the cubic overlap scale.
The gap is explicit, with no assumption on how the sample sizes are rounded. -/
theorem cubic (p : Budget) :
    (∀ i, PureLDP (witness p i) p.eps ∧
      Calibrated (witness p i) (fun _ => p.a/(50*dim i)) ∧
      Faces (witness p i) (1/50) ∧
      (∀ j k, (∑ y, uniformAverage (witness p i) y * (sign (y j) * sign (y k))) =
        if j = k then 1 else 0) ∧
      (49/50:ℝ)^2/2 ≤ Balanced.momentRatio (witness p i) ∧
      Balanced.momentRatio (witness p i) ≤ 1) ∧
    ¬ Balanced.Overlap (witness p) := by
  have low (i : ℕ) : (49/50:ℝ)^2/2 ≤ Balanced.momentRatio (witness p i) := by
    have ht := dim_pos i
    apply (le_div_iff₀ (by positivity : 0 < (dim i:ℝ)^3)).mpr
    rw [div_mul_eq_mul_div]
    exact ((boundary p).1 i).2.2.2.2.2.1
  constructor
  · intro i
    have ht := dim_pos i
    obtain ⟨hp,hc,_,hf,hi,_,hhi⟩ := (boundary p).1 i
    exact ⟨hp,hc,hf,hi,low i,(div_le_one (by positivity : 0 < (dim i:ℝ)^3)).mpr hhi⟩
  · intro ho
    have hle := ge_of_tendsto ho (Eventually.of_forall low)
    norm_num at hle

theorem gap (p : Budget) (hn : ∀ i, 0 < n i)
    (hr : Tendsto (aspectRatio n dim) atTop (𝓝 100)) :
    limsup (fun i => (jointRisk (n i) (witness p i) : EReal)) atTop ≤
      (((1-79/10000*p.a^2)/4 : ℝ) : EReal) ∧
    (1-79/10000*p.a^2)/4 + 9/40000*p.a^2 < bench p := by
  have h : Tendsto (fun m => (n m:ℝ)/dim m) atTop (𝓝 (1/100)) := by
    simpa only [aspectRatio,inv_div,one_div,Function.comp_def] using
      hr.inv₀ (by norm_num : (100:ℝ) ≠ 0)
  have g : Tendsto (fun m => (dim m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp dim_top
  have hi : limsup (fun m => (jointRisk (n m) (witness p m) : EReal)) atTop ≤
      (((1-79/10000*p.a^2)/4 : ℝ) : EReal) := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [g.eventually (eventually_ge_atTop ((10:ℝ)^12)),
      h.eventually (Ici_mem_nhds (by norm_num : (999:ℝ)/100000 < 1/100)),
      h.eventually (Iic_mem_nhds (by norm_num : (1:ℝ)/100 < 1001/100000))] with m hm fl fh
    rw [EReal.coe_le_coe_iff,le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact finite_risk (frame m) p (dim_pos m) hm (hn m) fl fh
  exact ⟨hi,by linarith only [bench_lower p]⟩

theorem strict_edge (p : Budget) (hn : ∀ i, 0 < n i)
    (hn' : Tendsto n atTop atTop) (hr : Tendsto (aspectRatio n dim) atTop (𝓝 100))
    (hg : 0 < γ) (hg' : γ ≤ 1)
    (P : ∀ i, Channel (dim i)) (hp : ∀ i, PureLDP (P i) p.eps) (hc : calibrated P)
    (hf : ∀ᶠ i in atTop, Faces (P i) γ) (ho : Balanced.Overlap P) :
    limsup (fun i => (jointRisk (n i) (witness p i) : EReal)) atTop +
      ((9/40000*p.a^2 : ℝ) : EReal) <
      liminf (fun i => (jointRisk (n i) (P i) : EReal)) atTop := by
  have lo : (bench p : EReal) ≤ liminf (fun i => (jointRisk (n i) (P i) : EReal)) atTop :=
    Balanced.first_two (eps_pos p) hg hg' (Or.inl rfl : 1 = 1 ∨ 1 = 2)
      dim_pos hn' dim_top hp hc hf ho (by norm_num : (0:ℝ) < 100) hr
  have g := gap p hn hr
  refine lt_of_le_of_lt (add_le_add_left g.1 _) (lt_of_lt_of_le ?_ lo)
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
  exact g.2

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

/-- Any fixed improvement on the first Gaussian constant in a neighbourhood of
a positive aspect ratio forces a uniform cubic overlap lower bound. -/
theorem cubic_required (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hr : 0 < r) {d : ℝ} (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n T : ℕ, N ≤ n → N ≤ T →
      |(T:ℝ)/n - r| ≤ η →
      ∀ Q : Channel T, PureLDP Q ε → (∃ μ, Calibrated Q μ) → Faces Q γ →
      jointRisk n Q ≤ normalMinimax (gaussianMomentValue ε 1 / Real.sqrt r)/4 - d →
      η*(T:ℝ)^3 ≤ fourth Q := by
  by_contra! h
  have hbad (i : ℕ) := h (1/((i:ℝ)+1)) (by positivity) (i+1)
  choose n T hn ht hh Q hp hc hf hj hu using hbad
  have ht0 (i : ℕ) : 0 < T i := (Nat.succ_pos i).trans_le (ht i)
  have ht' : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ i).trans (ht i)) tendsto_id
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ i).trans (hn i)) tendsto_id
  have hs : Tendsto (aspectRatio n T) atTop (𝓝 r) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact hh i)
  have ho : Balanced.Overlap Q := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => Balanced.mr_nn _) ?_
    intro i
    have hti := ht0 i
    exact (div_le_iff₀ (by positivity : 0 < (T i:ℝ)^3)).mpr (hu i).le
  let z := normalMinimax (gaussianMomentValue ε 1 / Real.sqrt r)/4
  have hl := Balanced.first_two he hg hg' (Or.inl rfl : 1 = 1 ∨ 1 = 2) ht0 hn' ht' hp hc
    (Eventually.of_forall hf) ho hr hs
  have hlt : ((z-d:ℝ):EReal) < (z:EReal) := EReal.coe_lt_coe_iff.mpr (sub_lt_self z hd)
  obtain ⟨i,hi⟩ := (eventually_lt_of_lt_liminf (hlt.trans_le hl)).exists
  exact (not_lt_of_ge (hj i)) (EReal.coe_lt_coe_iff.mp hi)

#print axioms cubic_required
#print axioms strict_edge

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

section
variable {t : ℕ}

def isotropic (q : Channel t) :=
  ∀ i j, (∑ y, uniformAverage q y * (sign (y i)*sign (y j))) =
    if i = j then 1 else 0

def tailProb (q : Channel t) (a : ℝ) :=
  ∑ x, uniformAverage q x * ∑ y, uniformAverage q y *
    (if a*(t:ℝ) ≤ |Sprint.dot x y| then (1:ℝ) else 0)

lemma row_second {q : Channel t} (hi : isotropic q) (x : Row t) :
    ∑ y, uniformAverage q y * (Sprint.dot x y)^2 = (t:ℝ) := by
  have h (y : Row t) :
      uniformAverage q y * (Sprint.dot x y)^2 =
        ∑ i, ∑ j, sign (x i)*sign (x j) *
          (uniformAverage q y * (sign (y i)*sign (y j))) := by
    unfold Sprint.dot
    rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  have e (i : Fin t) :
      ∑ y, ∑ j, sign (x i)*sign (x j)*(uniformAverage q y*(sign (y i)*sign (y j))) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hi i]
    have hx : sign (x i)*sign (x i) = 1 := by cases x i <;> norm_num [sign]
    simp [hx]
  simp [e]

lemma tails_control {q : Channel t} {a : ℝ} (hi : isotropic q) :
    fourth q ≤ a^2*(t:ℝ)^3 + (t:ℝ)^4 * tailProb q a := by
  have pt (x y : Row t) : Sprint.dot x y ^ 4 ≤
      (a*(t:ℝ))^2 * Sprint.dot x y ^ 2 + (t:ℝ)^4 *
       (if a*(t:ℝ) ≤ |Sprint.dot x y| then (1:ℝ) else 0) := by
    split
    · rw [mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      simpa only [show (4:ℕ) = 2+2 from rfl,pow_add,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (dot_le x y) 4
    · rename_i h
      have hh := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) 2
      rw [sq_abs] at hh
      rw [mul_zero,add_zero]
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (Sprint.dot x y))]
  have ht : ∑ x, uniformAverage q x = 1 := High.total q
  have e : a^2*(t:ℝ)^3 = ∑ x, uniformAverage q x *
      ((a*(t:ℝ))^2 * (∑ y, uniformAverage q y * (Sprint.dot x y)^2)) := by
    simp_rw [row_second hi,← Finset.sum_mul,ht]
    ring
  unfold fourth tailProb
  rw [e,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_left_comm ((t:ℝ)^4),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (uniformAverage_nonneg _ _)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [mul_left_comm ((a*(t:ℝ))^2),mul_left_comm ((t:ℝ)^4),← mul_add]
  exact mul_le_mul_of_nonneg_left (pt x y) (uniformAverage_nonneg _ _)

end

end CorePaper
end

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

section
variable {t : ℕ}

lemma tail_cap {q : Channel t} {a : ℝ} (hi : isotropic q) (ha : 0 < a)
    (ht : 0 < t) : tailProb q a ≤ (1/a^2)/(t:ℝ) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have e : (1/a^2)/(t:ℝ) = ∑ x, uniformAverage q x *
      ((∑ y, uniformAverage q y * (Sprint.dot x y)^2) / (a*(t:ℝ))^2) := by
    have htq : ∑ x, uniformAverage q x = 1 := High.total q
    simp_rw [row_second hi,← Finset.sum_mul,htq]
    field_simp
  rw [e]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (uniformAverage_nonneg q x)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro y _
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (uniformAverage_nonneg q y)
  split
  · rename_i h
    apply (one_le_div (by positivity)).mpr
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h 2
  · positivity

lemma tail_floor {q : Channel t} {η : ℝ} (hi : isotropic q) (ht : 0 < t)
    (he : 0 < η) (h : η*(t:ℝ)^3 ≤ fourth q) :
    (η/2)/(t:ℝ) ≤ tailProb q (Real.sqrt (η/2)) := by
  have h1 := h.trans (tails_control (a:=Real.sqrt (η/2)) hi)
  rw [Real.sq_sqrt (by positivity)] at h1
  apply (div_le_iff₀ (by positivity : 0 < (t:ℝ))).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (t:ℝ)^3)).mp
  linarith only [h1]

end

/-- For isotropic output, a strict constant improvement forces two independent
reports to have absolute inner product linear in dimension with probability
of exact order 1/T, even without a leakage restriction. -/
theorem large_inner_product (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hr : 0 < r) {d : ℝ} (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n T : ℕ, N ≤ n → N ≤ T →
      |(T:ℝ)/n - r| ≤ η →
      ∀ Q : Channel T, PureLDP Q ε → (∃ μ, Calibrated Q μ) → Faces Q γ → isotropic Q →
      jointRisk n Q ≤ normalMinimax (gaussianMomentValue ε 1 / Real.sqrt r)/4 - d →
      (η/2)/(T:ℝ) ≤ tailProb Q (Real.sqrt (η/2)) ∧
      tailProb Q (Real.sqrt (η/2)) ≤ (2/η)/(T:ℝ) := by
  obtain ⟨η,hη,N,h⟩ := cubic_required he hg hg' hr hd
  refine ⟨η,hη,max N 1,?_⟩
  intro n T hn ht hs Q hp hc hf hi hj
  have hT : 0 < T := by omega
  have h4 := h n T (by omega) (by omega) hs Q hp hc hf hj
  refine ⟨tail_floor hi hT hη h4,?_⟩
  have hu := tail_cap hi (by positivity : 0 < Real.sqrt (η/2)) hT
  rw [Real.sq_sqrt (by positivity),one_div,inv_div] at hu
  exact hu

#print axioms large_inner_product

end CorePaper
end
