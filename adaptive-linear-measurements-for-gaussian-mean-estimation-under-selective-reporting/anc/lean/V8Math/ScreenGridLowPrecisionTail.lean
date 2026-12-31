import V8Math.ScreenGridTailScale

open Real Set V8.RealModel.QuadCheck
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel.ScreenGrid

private def tailCeil (num : ℤ) (den : ℕ) : ℤ := -(-num/(den:ℤ))

private theorem le_tailCeil (num : ℤ) {den : ℕ} (hd : 0 < den) :
    (num:ℝ)/den ≤ (tailCeil num den:ℝ) := by
  unfold tailCeil
  rw [Int.cast_neg,le_neg,← neg_div,← Int.cast_neg]
  exact grid_floor (-num) hd

private def smallProductLower (box : Box) (num : ℤ) : ℤ :=
  (if 0 ≤ num then box.lo else box.hi)*num

private def smallProductUpper (box : Box) (num : ℤ) : ℤ :=
  (if 0 ≤ num then box.hi else box.lo)*num

private theorem smallProductLower_le {p : Box} {x : ℝ} (hp : SmallTailHolds p x)
    (num : ℤ) (den : ℕ) : (smallProductLower p num:ℝ)/den ≤ (x*smallTailScale)*((num:ℝ)/den) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold smallProductLower
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_right hp.1 (by exact_mod_cast h)
  · push_cast
    exact mul_le_mul_of_nonpos_right hp.2 (by exact_mod_cast (le_of_not_ge h))

private theorem le_smallProductUpper {p : Box} {x : ℝ} (hp : SmallTailHolds p x)
    (num : ℤ) (den : ℕ) : (x*smallTailScale)*((num:ℝ)/den) ≤ (smallProductUpper p num:ℝ)/den := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold smallProductUpper
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_right hp.2 (by exact_mod_cast h)
  · push_cast
    exact mul_le_mul_of_nonpos_right hp.1 (by exact_mod_cast (le_of_not_ge h))

def directSubtractProduct (q p : Box) (lower upper : ℤ) (den : ℕ) : Box :=
  ⟨q.lo-tailCeil (smallProductUpper p upper) den,
    q.hi-smallProductLower p lower/(den:ℤ)⟩

theorem directSubtractProduct_holds {q p : Box} {Q₀ Φ₀ ratio : ℝ} {lower upper : ℤ} {den : ℕ}
    (hq : SmallTailHolds q Q₀) (hp : SmallTailHolds p Φ₀) (hΦ : 0 ≤ Φ₀) (hd : 0 < den)
    (hlo : (lower:ℝ)/den ≤ ratio) (hhi : ratio ≤ (upper:ℝ)/den) :
    SmallTailHolds (directSubtractProduct q p lower upper den) (Q₀-Φ₀*ratio) := by
  change (↑(q.lo-tailCeil (smallProductUpper p upper) den):ℝ) ≤ (Q₀-Φ₀*ratio)*smallTailScale ∧
    (Q₀-Φ₀*ratio)*smallTailScale ≤ (↑(q.hi-smallProductLower p lower/(den:ℤ)):ℝ)
  rw [Int.cast_sub,Int.cast_sub,sub_mul,mul_right_comm Φ₀ ratio]
  have hΦ' : 0 ≤ Φ₀*smallTailScale := mul_nonneg hΦ (Nat.cast_nonneg _)
  exact ⟨sub_le_sub hq.1 ((mul_le_mul_of_nonneg_left hhi hΦ').trans
      ((le_smallProductUpper hp upper den).trans (le_tailCeil _ hd))),
    sub_le_sub hq.2 (((grid_floor _ hd).trans (smallProductLower_le hp lower den)).trans
      (mul_le_mul_of_nonneg_left hlo hΦ'))⟩

def nearbyPad (d : ℤ) : ℤ := d*(70*10^32)

theorem nearbyPad_eq (d : ℤ) :
    (nearbyPad d:ℝ)/nearbyMassDenominator = micros d/240000 := by
  unfold nearbyPad nearbyMassDenominator micros
  push_cast
  ring

def directSmallNearbyTail (x : ℤ) : Box :=
  let i := x/10000
  let d := x%10000
  let anchor := balancedAnchor i.toNat
  let mass := nearbyMassHorner (i*10000) d
  let pad := nearbyPad d
  directSubtractProduct (downTailBox anchor.1) (downTailBox anchor.2)
    (mass-pad) (mass+pad) nearbyMassDenominator

theorem directSmallNearbyTail_holds {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 9000000) :
    SmallTailHolds (directSmallNearbyTail x) (Q (micros x)) := by
  let a := nearbyAnchor x
  let d := nearbyOffset x
  let A := micros a
  let D := micros d
  have hD : d ∈ Ico 0 10000 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hX : a+d=x := by
    unfold a d nearbyAnchor nearbyOffset
    exact Int.ediv_mul_add_emod x 10000
  have ha : 0 ≤ a := by
    unfold a nearbyAnchor
    exact mul_nonneg (Int.ediv_nonneg hx (by decide)) (by decide)
  have ha' : a ≤ 9000000 := by have := hD.1; omega
  have hA : A ∈ Icc 0 9 := by
    have hh : (a:ℝ) ≤ 9000000 := by exact_mod_cast ha'
    exact ⟨div_nonneg (by exact_mod_cast ha) (by norm_num),
      (div_le_iff₀ (by norm_num)).2 (by linarith only [hh])⟩
  have hD' : D ∈ Icc 0 (1/100) := by
    have hh : (d:ℝ) ≤ 10000 := by exact_mod_cast hD.2.le
    exact ⟨div_nonneg (by exact_mod_cast hD.1) (by norm_num),
      (div_le_iff₀ (by norm_num)).2 (by linarith only [hh])⟩
  have he : micros x = A+D := by
    dsimp only [A,D,micros]
    rw [← add_div,← Int.cast_add,hX]
  have hIndex : (x/10000).toNat = (a/10000).toNat := by
    dsimp only [a,nearbyAnchor]
    rw [Int.mul_ediv_cancel _ (by decide : (10000:ℤ) ≠ 0)]
  have hQ : ((balancedAnchor (x/10000).toNat).1).Holds (Q A) := by
    rw [hIndex,balancedAnchor_eq]
    exact nearbyQNode_holds hx
  have hPdf : ((balancedAnchor (x/10000).toNat).2).Holds (phi A) := by
    rw [hIndex,balancedAnchor_eq]
    exact nearbyPdfNode_holds hx
  let R := (Q A-Q (A+D))/phi A
  have hR : R-nearbyMassRatio A D = -(Q (A+D)-(Q A-phi A*nearbyMassRatio A D))/phi A := by
    dsimp only [R]
    field_simp [(phi_pos A).ne']
    ring
  have hError : |R-nearbyMassRatio A D| ≤ D/240000 := by
    rw [hR,abs_div,abs_neg,abs_of_nonneg (phi_pos A).le,div_le_iff₀ (phi_pos A)]
    simpa only [mul_comm (phi A)] using nearby_Q_error hA hD'
  have hLow : ((nearbyMassHorner a d-nearbyPad d:ℤ):ℝ)/nearbyMassDenominator ≤ R := by
    rw [Int.cast_sub,sub_div,nearbyMassHorner_eq,nearbyMassRatio_micro,nearbyPad_eq]
    have h := (abs_le.mp hError).1
    linarith only [h]
  have hHigh : R ≤ ((nearbyMassHorner a d+nearbyPad d:ℤ):ℝ)/nearbyMassDenominator := by
    rw [Int.cast_add,add_div,nearbyMassHorner_eq,nearbyMassRatio_micro,nearbyPad_eq]
    have h := (abs_le.mp hError).2
    linarith only [h]
  have hF : Q A-phi A*R = Q (A+D) := by
    dsimp only [R]
    field_simp [(phi_pos A).ne']
    ring
  rw [he,← hF]
  exact directSubtractProduct_holds (downTailBox_holds hQ) (downTailBox_holds hPdf)
    (phi_pos A).le (by decide) hLow hHigh

def directSmallTail (x : ℤ) : Box :=
  if 0 ≤ x ∧ x ≤ 9000000 then directSmallNearbyTail x else downTailBox (fastTailMicros x)

theorem directSmallTail_holds (x : ℤ) : SmallTailHolds (directSmallTail x) (Q (micros x)) := by
  unfold directSmallTail
  split_ifs with h
  · exact directSmallNearbyTail_holds h.1 h.2
  · exact downTailBox_holds (fastTailMicros_sound x)

theorem inflatedDirectSmallTail_holds (x : ℤ) :
    (inflateTail directSmallTail x).Holds (Q (micros x)) :=
  (directSmallTail_holds x).inflate

theorem inflatedDirectSmallTail_order (x : ℤ) :
    (inflateTail directSmallTail x).lo ≤ (inflateTail directSmallTail x).hi := by
  obtain ⟨h₀,h₁⟩ := inflatedDirectSmallTail_holds x
  exact_mod_cast h₀.trans h₁

end V8.RealModel.ScreenGrid

#print axioms V8.RealModel.ScreenGrid.inflatedDirectSmallTail_holds

