import ProjectionLaw
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 2400000
variable {K : ℝ} (a : Ordinary K)

def testU := if a.sparse then (a.k:ℝ)*a.z else 0
def testP (j r : ℕ) :=
  if j = chosenCell a.cells r then
    if a.sparse then 0 else 4*a.z*baseMass a r/selectedMass a.cells r
  else 0
def testTilt (t p : ℝ) (d : Bool) :=
  -(a.k:ℝ) * ((if d then 2 else -2)*(p-1/2)/t)

/-- Integrate a function of the count and the *unprojected* test.
    The two tilting coins are inside the p integral. The adjacent
    experiment retains all cells, including unselected ones. -/
def ordinaryPay (t : ℝ) (g : ℕ → ℝ → ℝ) :=
  windowAvg (margin a) (fun p =>
    (tilted p t a.xs (fun i => g i (testTilt a t p true)) +
      bern p a.xs.length (fun i => g i (testTilt a t p false)))/(2*a.k)) +
  windowAvg (margin a) (fun p => bern p a.xs.length (fun i => g i (testU a))) / a.k +
  (bern (margin a) a.xs.length (fun i => g i (-4*a.z)) +
    bern (1-margin a) a.xs.length (fun i => g i (-4*a.z)))/2/4 +
  (∑ i ∈ range (a.xs.length+1), ∑ j ∈ range a.k, pairMass a.cells j i * g i (testP a j i))/4 +
  (1/2-2/(a.k:ℝ))*g 0 0

theorem tilt_factor (p t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) (b : ℝ) :
    tilted p t xs (fun i => b*h i) = b*tilted p t xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons z xs ih =>
    rw [tilted,tilted,ih (fun i => h (i+1)),ih h]
    ring

theorem bern_factor (p : ℝ) (m : ℕ) (h : ℕ → ℝ) (b : ℝ) :
    bern p m (fun i => b*h i) = b*bern p m h := by
  simpa only [at_zero,List.length_replicate] using
    tilt_factor p 0 (List.replicate m (0:ℝ)) h b

theorem adjacent_pay (r : ℕ) (hr : r ≤ a.xs.length) (f : ℝ → ℝ) :
    (∑ i ∈ range (a.xs.length+1), ∑ j ∈ range a.k,
      pairMass a.cells j i * (f (testP a j i)*hit r i)) =
    ∑ j ∈ range a.k, pairMass a.cells j r * f (testP a j r) := by
  rw [sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_of_le hr))]
  · simp [hit]
  · intro i _ h
    simp [hit,h]

theorem tilt_joint_integral (t : ℝ) (r : ℕ) :
    windowAvg (margin a) (fun p =>
      (tilted p t a.xs (hit r) + bern p a.xs.length (hit r))/(2*a.k)) =
      tiltJoint a t r := by
  have hu : IntegrableOn (fun p => tilted p t a.xs (hit r))
      (Set.Ioc (margin a) (1-margin a)) :=
    (tilt_continuous _ _ _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hv : IntegrableOn (fun p => bern p a.xs.length (hit r))
      (Set.Ioc (margin a) (1-margin a)) :=
    (bern_continuous _ _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  unfold tiltJoint tiltedAt gammaAt windowAvg
  rw [integral_div,integral_add hu hv,div_right_comm,add_div]

theorem pay_mass (t : ℝ) (r : ℕ) (hr : r ≤ a.xs.length) :
    ordinaryPay a t (fun i _ => hit r i) = ordinaryMass a t r := by
  have hh := adjacent_pay a r hr (fun _ => 1)
  simp only [one_mul,mul_one] at hh
  unfold ordinaryPay
  rw [hh,tilt_joint_integral]
  rfl

theorem pay_signed (t : ℝ) (r : ℕ) (hr : r ≤ a.xs.length) :
    ordinaryPay a t (fun i y => y*hit r i) = ordinarySigned a t r := by
  have hh := adjacent_pay a r hr (fun y => y)
  have he : (∑ j ∈ range a.k, pairMass a.cells j r * testP a j r) =
      selectedMass a.cells r *
        (if a.sparse then 0 else 4*a.z*baseMass a r/selectedMass a.cells r) := by
    rw [sum_eq_single_of_mem (chosenCell a.cells r) (chosen_bounds a.cells r hr).1]
    · simp [selectedMass,testP]
    · intro j _ h
      simp [testP,h]
  unfold ordinaryPay
  rw [hh,he]
  simp only [tilt_factor,bern_factor,zero_mul,mul_zero,add_zero]
  have hu : windowAvg (margin a) (fun p => testU a * bern p a.xs.length (hit r)) =
      testU a * baseMass a r := by
    unfold baseMass gammaAt windowAvg
    rw [integral_const_mul]
    ring
  rw [hu]
  unfold ordinarySigned edgeMass endAt testU tiltSigned
  simp only [testTilt,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem ordinary_orthogonal (j : ℕ) (h : ℕ → ℝ) :
    (∑ r ∈ range (a.xs.length+1),
      (ordinaryPay a (scaleAt a j) (fun i y => y*hit r i) -
       projectionAt a j r * ordinaryPay a (scaleAt a j) (fun i _ => hit r i))*h r) = 0 := by
  apply sum_eq_zero
  intro r hr
  have hm := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [pay_signed a _ _ hm,pay_mass a _ _ hm]
  change ((atScale a j).Δ r - projectionAt a j r * (atScale a j).π r)*h r = 0
  unfold projectionAt
  by_cases hz : (atScale a j).π r = 0
  · have hb := (atScale a j).bound r hr
    rw [hz,mul_zero,abs_nonpos_iff] at hb
    simp [hz,hb]
  rw [div_mul_cancel₀ _ hz,sub_self,zero_mul]


variable {k m : ℕ}

/-- The zero-based cell assignment can have arbitrary multiplicity.
    Both the directions and the adjacent-cell count law use this same array. -/
def occupancy (slots : Fin m → Fin k) (hk : 0 < k) : CellCounts k m where
  c := fun j => (univ.filter (fun i : Fin m => (slots i).val < j)).card
  mono := by
    intro i j hij
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 hij⟩
  start := by simp
  finish := by simp
  hk := hk

def cellDirection (i : Fin k) : ℝ := (2*(i.val:ℝ)+1-k)/(2*k)

theorem direction_range (i : Fin k) : |cellDirection i| ≤ 1/2 := by
  have hu : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
  have hk : 0 < (k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  unfold cellDirection
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*k),div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩

theorem mean_range (xs : List ℝ) (hb : ∀ x ∈ xs, |x| ≤ 1/2) :
    |xs.sum / xs.length| ≤ 1/2 ∧ xs.sum = xs.sum / xs.length * xs.length := by
  have h : |xs.sum| ≤ (xs.length:ℝ)/2 := by
    induction xs with
    | nil => simp
    | cons z xs ih =>
      have ht := ih (fun x hx => hb x (by simp [hx]))
      rw [List.sum_cons,List.length_cons,Nat.cast_add_one]
      exact (abs_add_le _ _).trans (by linarith [hb z (by simp)])
  by_cases he : xs.length = 0
  · simp [List.length_eq_zero_iff.mp he]
  have hp : 0 < (xs.length:ℝ) := by positivity
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,div_mul_cancel₀ _ hp.ne']
  exact ⟨by linarith,rfl⟩

def windowFromCells (slots : Fin m → Fin k) (hk : 4 ≤ (k:ℝ))
    (hK : (k:ℝ) ≤ K) (A : ℝ) : Ordinary K := by
  let xs := List.ofFn (fun i => cellDirection (slots i))
  have dir : ∀ z ∈ xs, |z| ≤ 1/2 := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact direction_range _
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  exact {
    k := k
    hk := hk
    hK := hK
    xs := xs
    dir := dir
    z := xs.sum / xs.length
    mean := (mean_range xs dir).2
    hz := (mean_range xs dir).1
    cells := by
      rw [show xs.length = m by simp [xs]]
      exact occupancy slots hk'
    sparse := decide ((m:ℝ) < A*Real.sqrt k) }

theorem windowFromCells_length (slots : Fin m → Fin k) (hk : 4 ≤ (k:ℝ))
    (hK : (k:ℝ) ≤ K) (A : ℝ) :
    (windowFromCells slots hk hK A).xs.length = m := List.length_ofFn

theorem raw_adjacent_cap (r j : ℕ) (hr : r ≤ a.xs.length) : |testP a j r| ≤ 4*K := by
  have hK : 0 < K := by linarith [a.hk,a.hK]
  unfold testP
  split_ifs <;> simp [hK.le]
  rw [mul_div_assoc,abs_mul,abs_of_nonneg (div_nonneg (base_bounds a r hr).1
    (selected_positive a.cells r hr).le)]
  have ha : |4*a.z| ≤ 2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [a.hz]
  exact (mul_le_mul ha (transport_cap a r hr)
    (div_nonneg (base_bounds a r hr).1 (selected_positive a.cells r hr).le)
    (by norm_num)).trans (by linarith [a.hK])


theorem raw_tilt_cap {t p : ℝ} (ht : ValidStep a t)
    (hp : p ∈ Set.Ioc (margin a) (1-margin a)) (d : Bool) :
    |testTilt a t p d| ≤ K/t := by
  have ht' := ht.1
  have hl := (margin_bounds a).1
  have hm : |p-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hd : |(if d then (2:ℝ) else -2)| = 2 := by cases d <;> norm_num
  unfold testTilt
  rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_div,abs_mul,hd,abs_of_pos ht']
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht'.le
  nlinarith [a.hK,Nat.cast_nonneg (α:=ℝ) a.k]

theorem zero_outside {t : ℝ} (ht : ValidStep a t) (f : ℝ → ℝ)
    (hf : ∀ y, |y| ≤ 4*K/t → f y = 0) : ordinaryPay a t (fun _ y => f y) = 0 := by
  have hK : 0 < K := by linarith [a.hk,a.hK]
  have ht' := ht.1
  have ht1 : t ≤ 1 := by linarith [ht.2,(margin_bounds a).2]
  have h4 : 4*K ≤ 4*K/t := by rw [le_div_iff₀ ht']; nlinarith
  have hu : f (testU a) = 0 := by
    apply hf
    apply le_trans _ h4
    unfold testU
    split
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      nlinarith [a.hz,a.hk,a.hK]
    · simp [hK.le]
  have he : f (-4*a.z) = 0 := by
    apply hf
    apply le_trans _ h4
    rw [abs_mul]
    norm_num
    linarith [a.hz,a.hk,a.hK]
  have h0 : f 0 = 0 := hf 0 (by rw [abs_zero]; positivity)
  have hb (p : ℝ) (m : ℕ) : bern p m (fun _ => 0) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [bern,ih]
  have hz (p : ℝ) (xs : List ℝ) : tilted p t xs (fun _ => 0) = 0 := by
    induction xs with
    | nil => rfl
    | cons z xs ih => simp [tilted,ih]
  have hp : (∑ i ∈ range (a.xs.length+1), ∑ j ∈ range a.k,
      pairMass a.cells j i * f (testP a j i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j _
    rw [hf _ ((raw_adjacent_cap a i j (Nat.le_of_lt_succ (mem_range.mp hi))).trans h4),mul_zero]
  unfold ordinaryPay
  simp only [hu,he,h0,hb,hp,windowAvg,integral_zero,zero_div,add_zero,mul_zero]
  suffices (∫ p in Set.Ioc (margin a) (1-margin a),
      (tilted p t a.xs (fun _ => f (testTilt a t p true)) +
       bern p a.xs.length (fun _ => f (testTilt a t p false)))/(2*a.k)) = 0 by rw [this,zero_div]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp'
  have hd (d : Bool) : f (testTilt a t p d) = 0 := hf _
    ((raw_tilt_cap a ht hp' d).trans (div_le_div_of_nonneg_right (by linarith) ht'.le))
  simp [hd,hb,hz]

end Dropout

#print axioms Dropout.tilt_factor
#print axioms Dropout.bern_factor
#print axioms Dropout.adjacent_pay
#print axioms Dropout.tilt_joint_integral
#print axioms Dropout.pay_mass
#print axioms Dropout.pay_signed
#print axioms Dropout.ordinary_orthogonal
#print axioms Dropout.direction_range
#print axioms Dropout.mean_range
#print axioms Dropout.windowFromCells_length
#print axioms Dropout.raw_adjacent_cap
#print axioms Dropout.raw_tilt_cap
#print axioms Dropout.zero_outside
