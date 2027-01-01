import OrdinaryWindow
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 2000000
variable {K : ℝ} (a : Ordinary K)

def baseMass := gammaAt (margin a) a.xs.length
def edgeMass := endAt (margin a) a.xs.length
def zeroMass (r : ℕ) := (1/2-2/(a.k:ℝ))*hit r 0
def ordinaryMass (t : ℝ) (r : ℕ) :=
  tiltJoint a t r + baseMass a r / a.k + edgeMass a r/4 +
    adjacentMass a.cells r/4 + zeroMass a r
def ordinarySigned (t : ℝ) (r : ℕ) :=
  tiltSigned a t r + (-4*a.z)*(edgeMass a r/4) +
    (if a.sparse then (a.k:ℝ)*a.z else 0)*(baseMass a r/a.k) +
    (if a.sparse then 0 else 4*a.z*baseMass a r/selectedMass a.cells r)*
      (selectedMass a.cells r/4)

theorem base_bounds (r : ℕ) (hr : r ≤ a.xs.length) :
    0 ≤ baseMass a r ∧ baseMass a r ≤ 2/((a.xs.length:ℝ)+1) :=
  gamma_bounds (margin_bounds a).1 (margin_bounds a).2 _ r hr

theorem edge_nonneg (r : ℕ) : 0 ≤ edgeMass a r := by
  obtain ⟨hl,hu⟩ := margin_bounds a
  exact div_nonneg (add_nonneg
    (bern_atom_nonneg _ ⟨hl.le,by linarith⟩ _ r)
    (bern_atom_nonneg _ ⟨by linarith,by linarith⟩ _ r)) (by norm_num)

theorem zero_nonneg (r : ℕ) : 0 ≤ zeroMass a r := by
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  apply mul_nonneg
  · rw [sub_nonneg,div_le_iff₀ hk]
    linarith [a.hk]
  · unfold hit
    split <;> norm_num

theorem transport_cap (r : ℕ) (hr : r ≤ a.xs.length) :
    baseMass a r / selectedMass a.cells r ≤ 2*a.k := by
  let j := chosenCell a.cells r
  have hj : j < a.k := mem_range.mp (chosen_bounds a.cells r hr).1
  have hc : a.cells.c (j+1) ≤ a.xs.length :=
    (a.cells.mono (show j+1 ≤ a.k from hj)).trans_eq a.cells.finish
  have hb : (blockSize a.cells j:ℝ) ≤ a.xs.length := by
    exact_mod_cast (Nat.sub_le _ _).trans hc
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  rw [selected_formula _ _ hr,one_div,div_inv_eq_mul]
  change baseMass a r * ((a.k:ℝ)*(blockSize a.cells j+1)) ≤ _
  refine (mul_le_mul_of_nonneg_right (base_bounds a r hr).2 (by positivity)).trans ?_
  field_simp
  linarith

theorem mass_dominates {t : ℝ} (ht : ValidStep a t) (r : ℕ) (hr : r ≤ a.xs.length) :
    baseMass a r/a.k ≤ ordinaryMass a t r := by
  have h := (base_bounds a r hr).1
  have ht0 : 0 ≤ tiltJoint a t r :=
    div_nonneg (add_nonneg (tilted_nonneg a ht r) h) (by positivity)
  unfold ordinaryMass
  linarith [edge_nonneg a r,zero_nonneg a r,adjacent_nonneg a.cells r]

theorem ordinary_total (t : ℝ) : ∑ r ∈ range (a.xs.length+1), ordinaryMass a t r = 1 := by
  have hd : margin a < 1/2 := by linarith [(margin_bounds a).2]
  have hz : ∑ r ∈ range (a.xs.length+1), zeroMass a r = 1/2-2/(a.k:ℝ) := by
    unfold zeroMass
    rw [← mul_sum]
    simp [hit]
  unfold ordinaryMass tiltJoint baseMass edgeMass
  simp only [sum_add_distrib,← Finset.sum_div]
  rw [tilted_sum _ _ _ hd,gamma_sum _ _ hd,end_sum,adjacent_total,hz]
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  field_simp
  ring

theorem signed_atom (t : ℝ) (r : ℕ) (hr : r ≤ a.xs.length) :
    ordinarySigned a t r = a.z*(baseMass a r-edgeMass a r) -
      forwardAt (margin a) t a.xs r := by
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  have hp := selected_positive a.cells r hr
  unfold ordinarySigned
  rw [signed_difference]
  split <;> field_simp <;> ring

theorem signed_table (t : ℝ) (h : ℕ → ℝ) :
    (∑ i ∈ range (a.xs.length+1), ordinarySigned a t i*h i) =
      a.z*(windowAvg (margin a) (fun p => bern p a.xs.length h) -
        (bern (margin a) a.xs.length h+bern (1-margin a) a.xs.length h)/2)
        - windowAvg (margin a) (fun p => forwardTest p t a.xs h) := by
  rw [← gamma_table,← end_table,← forward_table,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  rw [signed_atom a t r (Nat.le_of_lt_succ (mem_range.mp hr))]
  unfold baseMass edgeMass
  ring

theorem signed_limit {t : ℝ} (ht : ValidStep a t) (r : ℕ) (hr : r ≤ a.xs.length) :
    |ordinarySigned a t r| ≤ K/t * ordinaryMass a t r := by
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  have hg := (base_bounds a r hr).1
  have he := edge_nonneg a r
  have ht0 : 0 ≤ tiltJoint a t r :=
    div_nonneg (add_nonneg (tilted_nonneg a ht r) hg) (by positivity)
  have ht1 := ht.1
  have ht2 : t ≤ 1 := by linarith [ht.2,(margin_bounds a).2]
  have haux : |a.z*(baseMass a r-edgeMass a r)| ≤ baseMass a r+edgeMass a r := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right a.hz (abs_nonneg _)).trans
    have h : |baseMass a r-edgeMass a r| ≤ baseMass a r+edgeMass a r :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have h1 : baseMass a r ≤ (a.k:ℝ)/t * (baseMass a r/a.k) := by
    field_simp
    nlinarith
  have h2 : edgeMass a r ≤ (a.k:ℝ)/t * (edgeMass a r/4) := by
    have h : 4*t ≤ a.k := by linarith [a.hk]
    field_simp
    nlinarith
  have hm : 0 ≤ ordinaryMass a t r := (div_nonneg hg hk.le).trans (mass_dominates a ht r hr)
  rw [signed_atom a t r hr]
  apply (abs_sub _ _).trans
  apply (add_le_add haux (forward_bound a ht r)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a.hK ht1.le) hm)
  unfold ordinaryMass
  have h3 := mul_nonneg (div_nonneg hk.le ht1.le)
    (add_nonneg (div_nonneg (adjacent_nonneg a.cells r) (by norm_num : (0:ℝ) ≤ 4))
      (zero_nonneg a r))
  linarith

def ordinarySlice {t : ℝ} (ht : ValidStep a t) :
    CountSlice a.k (margin a) t (K^2) K where
  xs := a.xs
  z := a.z
  hz := a.mean
  hv := variance_limit a
  π := ordinaryMass a t
  Δ := ordinarySigned a t
  hp := fun r hr =>
    have h := Nat.le_of_lt_succ (mem_range.mp hr)
    (div_nonneg (base_bounds a r h).1 (by positivity)).trans (mass_dominates a ht r h)
  mass := ordinary_total a t
  bound := fun r hr => signed_limit a ht r (Nat.le_of_lt_succ (mem_range.mp hr))
  mix := by
    intro h
    rw [← gamma_table,Finset.sum_div]
    apply sum_le_sum
    intro r hr
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (mass_dominates a ht r
      (Nat.le_of_lt_succ (mem_range.mp hr))) (sq_nonneg _)
  moment := signed_table a t

end Dropout

#print axioms Dropout.base_bounds
#print axioms Dropout.edge_nonneg
#print axioms Dropout.zero_nonneg
#print axioms Dropout.transport_cap
#print axioms Dropout.mass_dominates
#print axioms Dropout.ordinary_total
#print axioms Dropout.signed_atom
#print axioms Dropout.signed_table
#print axioms Dropout.signed_limit
