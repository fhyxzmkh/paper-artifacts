import V8Math.TwoPivotRank

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace V8.RealModel.Ranks
noncomputable section

variable {n : ℕ}

def bucket (x y z : ℝ) : Fin 3 := if z < x then 0 else if z < y then 1 else 2

theorem bucket_meas (x y : ℝ) : Measurable (bucket x y) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

def bucketNumber (a : Fin n → Fin 3) (j : Fin 3) : ℕ :=
  ∑ i, if a i = j then 1 else 0

def bucketTypes (n r s : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter (fun a => bucketNumber a 0 = r ∧ bucketNumber a 0 + bucketNumber a 1 = s)

def twoRankCoefficient (n r s : ℕ) := (bucketTypes n r s).card

theorem bucketNumber_sum (a : Fin n → Fin 3) :
    bucketNumber a 0 + bucketNumber a 1 + bucketNumber a 2 = n := by
  have h (i : Fin n) : (∑ j : Fin 3, if a i = j then 1 else 0) = 1 := by simp
  have hs : (∑ j : Fin 3, bucketNumber a j) = n := by
    unfold bucketNumber
    rw [Finset.sum_comm]
    simp [h]
  simpa only [Fin.sum_univ_three,add_assoc] using hs

theorem bucket_below (u : Reports n) {x y : ℝ} (hxy : x ≤ y) :
    below u x = bucketNumber (fun i => bucket x y (u i)) 0 ∧
      below u y = bucketNumber (fun i => bucket x y (u i)) 0 +
        bucketNumber (fun i => bucket x y (u i)) 1 := by
  constructor
  · unfold below bucketNumber
    apply Finset.sum_congr rfl
    intro i _
    unfold bucket
    by_cases h : u i < x
    · simp [h]
    · by_cases h' : u i < y <;> simp [h,h']
  · unfold below bucketNumber
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold bucket
    by_cases h : u i < x
    · simp [h,h.trans_le hxy]
    · by_cases h' : u i < y <;> simp [h,h']

def bucketCell (x y : ℝ) (j : Fin 3) : Set ℝ := bucket x y ⁻¹' {j}

theorem bucketCell_mass {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (j : Fin 3) :
    uniformCoin.real (bucketCell x y j) = ![x,y-x,1-y] j := by
  fin_cases j
  · change uniformCoin.real (bucketCell x y 0) = x
    have he : bucketCell x y 0 = Iio x := by
      ext z
      by_cases h : z < x
      · simp [bucketCell,bucket,h]
      · by_cases hy' : z < y <;> simp [bucketCell,bucket,h,hy']
    rw [he]
    exact coin_prob ⟨hx,hxy.trans hy⟩
  · change uniformCoin.real (bucketCell x y 1) = y-x
    have he : bucketCell x y 1 = Ico x y := by
      ext z
      by_cases h : z < x
      · simp [bucketCell,bucket,h,not_le.mpr h]
      · by_cases hy' : z < y <;> simp [bucketCell,bucket,h,hy',le_of_not_gt h]
    rw [he,Measure.real_def,uniformCoin,Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico hx hy),Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  · change uniformCoin.real (bucketCell x y 2) = 1-y
    have he : bucketCell x y 2 = Ici y := by
      ext z
      by_cases h : z < x
      · simp [bucketCell,bucket,h,not_le.mpr (h.trans_le hxy)]
      · by_cases hy' : z < y <;> simp [bucketCell,bucket,h,hy',not_le.mpr,le_of_not_gt]
    rw [he,Measure.real_def,uniformCoin,Measure.restrict_apply measurableSet_Ici,
      show Ici y ∩ Ico 0 1 = Ico y 1 by
        ext z
        simp only [mem_inter_iff,mem_Ici,mem_Ico]
        constructor
        · exact fun h => ⟨h.1,h.2.2⟩
        · exact fun h => ⟨h.1,hx.trans (hxy.trans h.1),h.2⟩,
      Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]


theorem bucket_is_zero {x y z : ℝ} (_hxy : x ≤ y) : z < x ↔ bucket x y z = 0 := by
  by_cases hx : z < x
  · simp [bucket,hx]
  · by_cases hy : z < y <;> simp [bucket,hx,hy]

theorem bucket_is_two {x y z : ℝ} (hxy : x ≤ y) : bucket x y z = 2 ↔ y ≤ z := by
  by_cases hx : z < x
  · simp [bucket,hx,not_le.mpr (hx.trans_le hxy)]
  · by_cases hy : z < y <;> simp [bucket,hx,hy,not_le.mpr,le_of_not_gt]

theorem bucketCell_zero (x y : ℝ) : bucketCell x y 0 = Iio x := by
  ext z
  by_cases hx : z < x
  · simp [bucketCell,bucket,hx]
  · by_cases hy : z < y <;> simp [bucketCell,bucket,hx,hy]

theorem bucketCell_two {x y : ℝ} (hxy : x ≤ y) : bucketCell x y 2 = Ici y := by
  ext z
  exact bucket_is_two hxy

def bucketBox (x y : ℝ) (a : Fin n → Fin 3) : Set (Reports n) :=
  Set.pi univ (fun i => bucketCell x y (a i))

theorem bucketBox_meas (x y : ℝ) (a : Fin n → Fin 3) : MeasurableSet (bucketBox x y a) :=
  MeasurableSet.pi countable_univ (fun i _ => bucket_meas x y (measurableSet_singleton (a i)))

theorem bucketBox_fiber (x y : ℝ) (a : Fin n → Fin 3) :
    bucketBox x y a = (fun u : Reports n => fun i => bucket x y (u i)) ⁻¹' {a} := by
  ext u
  simp only [bucketBox,Set.mem_pi,mem_univ,true_implies,bucketCell,mem_preimage,mem_singleton_iff,funext_iff]

theorem bucketBox_disjoint (x y : ℝ) (r s : ℕ) :
    PairwiseDisjoint (↑(bucketTypes n r s) : Set (Fin n → Fin 3)) (bucketBox x y) := by
  intro a _ b _ hab
  change Disjoint (bucketBox x y a) (bucketBox x y b)
  rw [bucketBox_fiber,bucketBox_fiber]
  exact (disjoint_singleton.mpr hab).preimage _

theorem two_count_boxes {x y : ℝ} (hxy : x ≤ y) (r s : ℕ) :
    {u : Reports n | below u x = r ∧ below u y = s} = ⋃ a ∈ bucketTypes n r s, bucketBox x y a := by
  ext u
  simp only [mem_ofPred_eq,(bucket_below u hxy).1,(bucket_below u hxy).2,mem_iUnion,
    bucketBox_fiber,mem_preimage,mem_singleton_iff,bucketTypes,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact h

theorem two_count_mass {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (r s : ℕ) :
    (uniformSample n).real {u | below u x = r ∧ below u y = s} =
      (twoRankCoefficient n r s:ℝ)*x^r*(y-x)^(s-r)*(1-y)^(n-s) := by
  let choices := bucketTypes n r s
  let box := bucketBox (n := n) x y
  rw [two_count_boxes hxy,measureReal_biUnion_finset (bucketBox_disjoint x y r s)
    (fun a _ => bucketBox_meas x y a)]
  have hM (a : Fin n → Fin 3) (ha : a ∈ choices) :
      (uniformSample n).real (box a) = x^r*(y-x)^(s-r)*(1-y)^(n-s) := by
    have ha' : bucketNumber a 0 = r ∧ bucketNumber a 0 + bucketNumber a 1 = s :=
      (Finset.mem_filter.mp ha).2
    have hb := bucketNumber_sum a
    have hprod (i : Fin n) :
        ![x,y-x,1-y] (a i) = (if a i = 0 then x else 1)*
          (if a i = 1 then y-x else 1)*(if a i = 2 then 1-y else 1) := by
      generalize a i = j
      fin_cases j <;> simp
    have hP (j : Fin 3) (c : ℝ) : (∏ i, if a i = j then c else 1) = c^(bucketNumber a j) := by
      rw [← Finset.prod_filter,Finset.prod_const,bucketNumber,← Finset.sum_filter]
      simp
    unfold box bucketBox
    rw [Measure.real_def,uniformSample,Measure.pi_pi,ENNReal.toReal_prod]
    simp_rw [← Measure.real_def,bucketCell_mass hx hxy hy,hprod,Finset.prod_mul_distrib,hP,ha'.1]
    rw [show bucketNumber a 1 = s-r by omega,show bucketNumber a 2 = n-s by omega]
  calc
    _ = ∑ a ∈ choices, x^r*(y-x)^(s-r)*(1-y)^(n-s) := Finset.sum_congr rfl hM
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,choices,twoRankCoefficient]
      ring


def jointPivotDensity (n r s : ℕ) (x y : ℝ) :=
  if x < y then (twoRankCoefficient n r s:ℝ)*x^r*(y-x)^(s-r)*(1-y)^(n-s) else 0

theorem two_rank_density_integral (r s : Fin (n+2)) (hrs : r < s)
    {f : ℝ → ℝ → ℝ} (mf : Measurable (fun v : ℝ × ℝ => f v.1 v.2))
    {C : ℝ} (hC : ∀ a b, |f a b| ≤ C) :
    (∫ u, f (order r u) (order s u) ∂uniformSample (n+2)) =
      ((n:ℝ)+2)*((n:ℝ)+1)*
        (∫ x, (∫ y, f x y*jointPivotDensity n r.val (s.val-1) x y ∂uniformCoin) ∂uniformCoin) := by
  rw [two_rank_integral r s hrs mf hC]
  congr 1
  let L := twoPivotMark (n := n) r.val (s.val-1) f
  have mL : Measurable L := twoPivotMark_meas r.val (s.val-1) mf
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hL (z : ℝ × (ℝ × Reports n)) : ‖L z‖ ≤ C := by
    rw [Real.norm_eq_abs]
    unfold L twoPivotMark
    split_ifs
    · exact hC _ _
    · simpa only [abs_zero] using hC0
  have hI : Integrable L (uniformCoin.prod (uniformCoin.prod (uniformSample n))) :=
    Integrable.of_bound mL.aestronglyMeasurable C (ae_of_all _ hL)
  change (∫ z, L z ∂uniformCoin.prod (uniformCoin.prod (uniformSample n))) = _
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [coin_interior] with x hx
  have hIx : Integrable (fun z => L (x,z)) (uniformCoin.prod (uniformSample n)) :=
    Integrable.of_bound (mL.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun z => hL _)
  rw [integral_prod _ hIx]
  apply integral_congr_ae
  filter_upwards [coin_interior] with y hy
  by_cases hxy : x < y
  · let E : Set (Reports n) := {u | below u x = r.val ∧ below u y = s.val-1}
    have hE : MeasurableSet E :=
      (below_meas measurable_id measurable_const (measurableSet_singleton r.val)).inter
        (below_meas measurable_id measurable_const (measurableSet_singleton (s.val-1)))
    have he (u : Reports n) : L (x,y,u) = E.indicator (fun _ => f x y) u := by
      simp [L,twoPivotMark,indicator,hxy,E]
    simp_rw [he]
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul]
    unfold E
    rw [two_count_mass hx.1.le hxy.le hy.2.le,jointPivotDensity,ite_eq_left hxy]
    ring
  · simp [L,twoPivotMark,jointPivotDensity,hxy]

end
end V8.RealModel.Ranks
