import AdjacentDraw
import RealizedWindow
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 2500000

variable {k : ℕ} {K : ℝ} (is : List (Fin k)) (hk : 4 ≤ (k:ℝ)) (hK : (k:ℝ) ≤ K)
    (A : ℝ)

def samplePair (g : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range k, (∫ q in (0:ℝ)..1, levelDraw (adjacentLevels j q) is (g j)) / k

include hk hK A in
theorem sample_pair_table (g : ℕ → ℕ → ℝ) :
    samplePair is g =
      ∑ r ∈ range (is.length+1), ∑ j ∈ range k,
        pairMass (listWindow is hk hK A).cells j r * g j r := by
  unfold samplePair
  rw [sum_comm (s:=range (is.length+1))]
  exact sum_congr rfl (fun j hj => adjacent_integral is hk hK A j (mem_range.mp hj) (g j))

/-- Primitive product draws on levels 0 through k, before integrating
    the mixture parameter or reducing to a law on counts. -/
def levelPay (t : ℝ) (g : ℕ → ℝ → ℝ) :=
  let a := listWindow is hk hK A
  let δ := 1/(k:ℝ)
  windowAvg δ (fun p =>
    (levelDraw (levelMass k p t) is (fun r => g r (testTilt a t p true)) +
     levelDraw (levelMass k p 0) is (fun r => g r (testTilt a t p false)))/(2*k)) +
  windowAvg δ (fun p => levelDraw (levelMass k p 0) is (fun r => g r (testU a))) / k +
  (levelDraw (levelMass k δ 0) is (fun r => g r (-4*a.z)) +
    levelDraw (levelMass k (1-δ) 0) is (fun r => g r (-4*a.z)))/2/4 +
  samplePair is (fun j r => g r (testP a j r)) / 4 +
  (1/2-2/(k:ℝ))*g 0 0

theorem exact_level_pay (t : ℝ) (g : ℕ → ℝ → ℝ) :
    levelPay is hk hK A t g = ordinaryPay (listWindow is hk hK A) t g := by
  have hl : (listWindow is hk hK A).xs.length = is.length := List.length_map (as:=is) cellDirection
  unfold levelPay ordinaryPay
  simp only [independent_levels,at_zero,List.length_map,sample_pair_table is hk hK A,hl]
  rfl

/-- Any space realizing the raw product draws may retain additional variables. -/
def realizeLevels {U : Type*} [MeasurableSpace U] (j : ℕ) (μ : Measure U)
    [IsProbabilityMeasure μ] (n : U → ℕ) (T : U → ℝ)
    (mn : Measurable n) (mt : Measurable T) (hn : ∀ u, n u ≤ is.length)
    (draw : ∀ g : ℕ → ℝ → ℝ, (∀ i, Continuous (g i)) →
      (∫ u, g (n u) (T u) ∂μ) =
      levelPay is hk hK A (scaleAt (listWindow is hk hK A) j) g) :
    RealizedWindow U (listWindow is hk hK A) j where
  law := μ
  prob := inferInstance
  n := n
  T := T
  mn := mn
  mt := mt
  bound := fun u => (hn u).trans_eq (List.length_map (f:=cellDirection) (as:=is)).symm
  sample := fun g hg => (draw g hg).trans (exact_level_pay is hk hK A _ g)

variable (a : Ordinary K)

def pairPay (f : ℝ → ℝ) :=
  ∑ r ∈ range (a.xs.length+1), ∑ j ∈ range a.k,
    pairMass a.cells j r * f (testP a j r)

theorem pair_selected (f : ℝ → ℝ) (hf : f 0 = 0) :
    pairPay a f = ∑ r ∈ range (a.xs.length+1),
      selectedMass a.cells r * f (testP a (chosenCell a.cells r) r) := by
  apply sum_congr rfl
  intro r hr
  rw [sum_eq_single_of_mem (chosenCell a.cells r)
    (chosen_bounds a.cells r (Nat.le_of_lt_succ (mem_range.mp hr))).1]
  · rfl
  · intro j _ hj
    simp [testP,hj,hf]

theorem pair_first_moment :
    pairPay a (fun t => |t|) = if a.sparse then 0 else 4*|a.z| := by
  rw [pair_selected _ _ (by simp)]
  by_cases hs : a.sparse
  · simp [testP,hs]
  rw [ite_eq_right hs]
  have h : (∑ r ∈ range (a.xs.length+1), baseMass a r) = 1 :=
    gamma_sum _ _ (by linarith [(margin_bounds a).2])
  calc
    _ = ∑ r ∈ range (a.xs.length+1), 4*|a.z| *baseMass a r := by
      apply sum_congr rfl
      intro r hr
      have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
      have hp := selected_positive a.cells r hr'
      simp only [testP,ite_true,hs,Bool.false_eq_true,ite_false,abs_div,abs_mul,abs_of_nonneg
        (base_bounds a r hr').1,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<4)]
      field_simp
    _ = _ := by rw [← mul_sum,h,mul_one]

theorem heavy_weight (H : Prop) [Decidable H] :
    pairPay a (fun t => |if H then t else 0|) ≤ if H then 2 else 0 := by
  by_cases hh : H
  · simp only [hh,ite_true,pair_first_moment]
    split <;> linarith [a.hz]
  · simp [hh,pairPay]


theorem diffuse_second (θ : ℝ) (hθ : 0 ≤ θ)
    (hb : ∀ j ∈ range a.k, (blockSize a.cells j:ℝ) ≤ θ * a.xs.length)
    (hm : 1 ≤ θ * a.xs.length) :
    pairPay a (fun t => t^2)/4 ≤ 16*θ*a.k*a.z^2 := by
  have hk : (0:ℝ) < a.k := by linarith [a.hk]
  have hmass : ∑ r ∈ range (a.xs.length+1), baseMass a r = 1 :=
    gamma_sum _ _ (by linarith [(margin_bounds a).2])
  rw [pair_selected _ _ (by norm_num),Finset.sum_div]
  apply le_trans (b:=∑ r ∈ range (a.xs.length+1), 16*θ*a.k*a.z^2 * baseMass a r)
  · apply sum_le_sum
    intro r hr
    have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
    have hp := selected_positive a.cells r hr'
    obtain ⟨hg,hu⟩ := base_bounds a r hr'
    have hl := hb _ (chosen_bounds a.cells r hr').1
    have h1 : baseMass a r / selectedMass a.cells r ≤ 4*θ*a.k := by
      rw [selected_formula _ _ hr',one_div,div_inv_eq_mul]
      apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
      field_simp
      nlinarith
    by_cases hs : a.sparse
    · simp only [testP,ite_true,hs]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div]
      positivity
    simp only [testP,ite_true,hs,Bool.false_eq_true,ite_false]
    have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*a.z^2*baseMass a r by positivity)
    field_simp at hh ⊢
    nlinarith
  · rw [← mul_sum,hmass,mul_one]


/-- A sign-dependent choice for the writing revision. Positions are
    zero-based. Repeat the largest center for z >= 0 and the smallest
    center otherwise. No sparse-window threshold is used. -/
def rankPick (m : ℕ) (z : ℝ) (r : ℕ) :=
  if 0 ≤ z then min r (m-1) else r-1

theorem rank_support {m : ℕ} (hm : 0 < m) (z : ℝ) {r : ℕ} (hr : r ≤ m)
    (c : ℕ → ℕ) (j : ℕ)
    (h : c j ≤ rankPick m z r ∧ rankPick m z r < c (j+1)) :
    c j ≤ r ∧ r ≤ c (j+1) := by
  unfold rankPick at h
  split at h <;> omega

theorem signed_rank_sum {m : ℕ} (z k : ℝ) (x : ℕ → ℝ)
    (hs : ∑ r ∈ range m, x r = (m:ℝ)*(k*z))
    (hlo : x 0 ≤ k*z) (hhi : k*z ≤ x (m-1)) :
    ((m:ℝ)+1)*(k*z^2) ≤ ∑ r ∈ range (m+1), z*x (rankPick m z r) := by
  unfold rankPick
  by_cases hz : 0 ≤ z
  · simp only [hz,ite_true]
    rw [sum_range_succ,min_eq_right (Nat.sub_le m 1),← mul_sum]
    have he : (∑ r ∈ range m, x (min r (m-1))) = ∑ r ∈ range m, x r := by
      apply sum_congr rfl
      intro r hr
      have h := mem_range.mp hr
      rw [min_eq_left (by omega)]
    rw [he,hs]
    linarith [mul_le_mul_of_nonneg_left hhi hz]
  · simp only [hz,ite_false]
    rw [sum_range_succ']
    simp only [Nat.add_sub_cancel,Nat.zero_sub,← mul_sum,hs]
    linarith [mul_le_mul_of_nonpos_left hlo (le_of_not_ge hz)]

theorem truncated_dom {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (m r : ℕ) (hr : r ≤ m) :
    (1-2*δ)*gammaAt δ m r ≤ 1/((m:ℝ)+1) := by
  have hf : IntegrableOn (fun p => bern p m (hit r)) (Set.Ioc (0:ℝ) 1) :=
    (bern_continuous m (hit r)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi : Set.Ioc δ (1-δ) ⊆ Set.Ioc (0:ℝ) 1 :=
    Set.Ioc_subset_Ioc hd.le (by linarith)
  have hn : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ bern x m (hit r) :=
    fun x hx => bern_atom_nonneg x ⟨hx.1.le,hx.2⟩ m r
  unfold gammaAt windowAvg
  rw [mul_div_cancel₀ _ (by linarith : 1-2*δ ≠ 0),← uniform_count m r hr,
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set hf (ae_restrict_of_forall_mem measurableSet_Ioc hn)
    (Filter.Eventually.of_forall (fun _ hx => hi hx))

theorem signed_rank_target {m : ℕ} (z k : ℝ) (hk : 8 ≤ k)
    (x y : ℕ → ℝ) (hs : ∑ r ∈ range m, x r = (m:ℝ)*(k*z))
    (hlo : x 0 ≤ k*z) (hhi : k*z ≤ x (m-1))
    (hy : ∀ r ≤ m, |y r| ≤ k/2)
    (hne : ∀ r ≤ m, |y r - x (rankPick m z r)| ≤ 1/2) :
    k*z^2 - 2*|z| ≤ ∑ r ∈ range (m+1), gammaAt (1/k) m r * (z*y r) := by
  have hk' : 0 < k := by linarith
  let scale := 1-2*(1/k)
  have hl : 3/4 ≤ scale := by unfold scale; field_simp; linarith
  let g := gammaAt (1/k) m
  let u := 1/((m:ℝ)+1)
  let d := fun r => u - scale*g r
  have hd (r : ℕ) (hr : r ∈ range (m+1)) : 0 ≤ d r :=
    sub_nonneg.mpr (truncated_dom (by positivity) (by rw [div_lt_iff₀ hk']; linarith) m r
      (Nat.le_of_lt_succ (mem_range.mp hr)))
  have hu : ∑ _r ∈ range (m+1), u = 1 := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    unfold u
    field_simp
  have hg : ∑ r ∈ range (m+1), g r = 1 :=
    gamma_sum _ _ (by rw [div_lt_iff₀ hk']; linarith)
  have hd' : ∑ r ∈ range (m+1), d r = 2*(1/k) := by
    unfold d
    rw [sum_sub_distrib,← mul_sum,hg,hu]
    unfold scale
    ring
  have h1 : ∑ r ∈ range (m+1), d r * (z*y r) ≤ |z| := by
    calc
      _ ≤ ∑ r ∈ range (m+1), d r * (|z| *(k/2)) := by
        apply sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_left _ (hd r hr)
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hy r (Nat.le_of_lt_succ (mem_range.mp hr))) (abs_nonneg _)
      _ = _ := by rw [← sum_mul,hd']; field_simp
  have h2 : ∑ r ∈ range (m+1), (z*x (rankPick m z r) - |z|/2) ≤
      ∑ r ∈ range (m+1), z*y r := by
    apply sum_le_sum
    intro r hr
    have he := mul_le_mul_of_nonneg_left (hne r (Nat.le_of_lt_succ (mem_range.mp hr))) (abs_nonneg z)
    rw [← abs_mul] at he
    linarith [(abs_le.mp he).1]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one] at h2
  have h3 : k*z^2 - |z|/2 ≤ ∑ r ∈ range (m+1), u*(z*y r) := by
    rw [← mul_sum]
    unfold u
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith [signed_rank_sum z k x hs hlo hhi]
  unfold d at h1
  simp only [sub_mul,mul_assoc scale,sum_sub_distrib] at h1
  simp only [← mul_sum] at h1 h3
  change _ ≤ ∑ r ∈ range (m+1), g r*(z*y r)
  apply le_of_mul_le_mul_left _ (show 0 < scale by linarith)
  have h4 : scale ≤ 1 := sub_le_self _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg z),
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ k*z^2 by positivity)]

end Dropout

#print axioms Dropout.sample_pair_table
#print axioms Dropout.exact_level_pay
#print axioms Dropout.pair_selected
#print axioms Dropout.pair_first_moment
#print axioms Dropout.heavy_weight
#print axioms Dropout.diffuse_second
#print axioms Dropout.rank_support
#print axioms Dropout.signed_rank_sum
#print axioms Dropout.truncated_dom
#print axioms Dropout.signed_rank_target
