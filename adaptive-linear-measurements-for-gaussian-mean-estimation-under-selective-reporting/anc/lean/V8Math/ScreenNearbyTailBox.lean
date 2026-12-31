import V8Math.ScreenNearbyGaussian
import V8Math.ScreenGridSurvivalFast

open Real Set
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace V8.RealModel
namespace QuadCheck

def nearbyAnchor (x : ℤ) : ℤ := (x / 10000)*10000
def nearbyOffset (x : ℤ) : ℤ := x % 10000

def nearbyMassNumerator (a d : ℤ) : ℤ :=
  let u : ℤ := 10^12
  1680*d*u^3-840*a*d^2*u^2+280*(a^2*d^3*u-d^3*u^2)+
    70*(3*a*d^4*u-a^3*d^4)+42*(d^5*u-2*a^2*d^5)-35*a*d^6-5*d^7

def nearbyMassDenominator : ℕ := 1680*(10^6)^7

theorem nearbyMassRatio_micro (a d : ℤ) :
    (nearbyMassNumerator a d:ℝ)/nearbyMassDenominator =
      nearbyMassRatio (ScreenGrid.micros a) (ScreenGrid.micros d) := by
  unfold nearbyMassNumerator nearbyMassDenominator nearbyMassRatio ScreenGrid.micros
  push_cast
  ring

def nearbyMassBox (a d : ℤ) : Box := frac (nearbyMassNumerator a d) nearbyMassDenominator

theorem nearbyMassBox_holds (a d : ℤ) :
    (nearbyMassBox a d).Holds (nearbyMassRatio (ScreenGrid.micros a) (ScreenGrid.micros d)) := by
  rw [← nearbyMassRatio_micro]
  exact frac_holds _ (by decide)

def nearbyMassError (d : ℤ) : ℤ := - (-(d*(S:ℤ)) / (10^6*240000))

theorem nearbyMassError_ge (d : ℤ) :
    ScreenGrid.micros d/240000 ≤ (nearbyMassError d:ℝ)/(S:ℝ) := by
  have h := Int.ediv_mul_le (-(d*(S:ℤ))) (by decide : (10^6*240000:ℤ)≠0)
  have h' : -((nearbyMassError d:ℤ)*(10^6*240000)) ≤ -(d*(S:ℤ)) := by
    simpa only [nearbyMassError,neg_mul,neg_neg] using h
  have h'' : (d:ℝ)*(S:ℝ) ≤ (nearbyMassError d:ℝ)*(10^6*240000) := by
    exact_mod_cast (neg_le_neg_iff.mp h')
  unfold ScreenGrid.micros
  rw [div_div,div_le_div_iff₀ (by norm_num) grid_pos]
  exact h''

def nearbyTailBox (Qnodes pdfNodes : ℤ → Box) (x : ℤ) : Box :=
  let a := nearbyAnchor x
  let d := nearbyOffset x
  Qnodes a - pdfNodes a * (nearbyMassBox a d).widen (nearbyMassError d)

theorem nearbyTailBox_holds {Qnodes pdfNodes : ℤ → Box} {x : ℤ}
    (hx : 0 ≤ x) (hx' : x ≤ 9000000)
    (hQ : (Qnodes (nearbyAnchor x)).Holds (Q (ScreenGrid.micros (nearbyAnchor x))))
    (hPdf : (pdfNodes (nearbyAnchor x)).Holds (phi (ScreenGrid.micros (nearbyAnchor x)))) :
    (nearbyTailBox Qnodes pdfNodes x).Holds (Q (ScreenGrid.micros x)) := by
  let a := nearbyAnchor x
  let d := nearbyOffset x
  let A := ScreenGrid.micros a
  let D := ScreenGrid.micros d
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
  have he : ScreenGrid.micros x = A+D := by
    dsimp only [A,D,ScreenGrid.micros]
    rw [← add_div,← Int.cast_add,hX]
  let R := (Q A-Q (A+D))/phi A
  have hE := nearby_Q_error hA hD'
  have hR : R-nearbyMassRatio A D = -(Q (A+D)-(Q A-phi A*nearbyMassRatio A D))/phi A := by
    dsimp only [R]
    field_simp [(phi_pos A).ne']
    ring
  have hMass : ((nearbyMassBox a d).widen (nearbyMassError d)).Holds R := by
    apply (nearbyMassBox_holds a d).widen
    rw [hR,abs_div,abs_neg,abs_of_nonneg (phi_pos A).le]
    refine (_root_.le_trans ((div_le_iff₀ (phi_pos A)).2 ?_) (nearbyMassError_ge d))
    simpa only [mul_comm (phi A)] using hE
  have hF : Q A-phi A*R = Q (A+D) := by
    dsimp only [R]
    field_simp [(phi_pos A).ne']
    ring
  unfold nearbyTailBox
  rw [he,← hF]
  exact hQ.sub (hPdf.mul hMass)

end QuadCheck
end V8.RealModel