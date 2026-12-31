import V8Math.QuadLipschitz

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

set_option maxRecDepth 10000

def bias : Box := ⟨b,b+1⟩
def root : Box := ⟨rt,rt+1⟩
def interval01 : Box := ⟨0,S⟩
def approx (k x : ℕ) : Box :=
  let z := horner k (x^2) 401
  (Box.point ((z.1:ℤ)-z.2)).widen (10^37)

theorem bias_holds : bias.Holds capBiasUnit := by
  obtain ⟨hl,hh⟩ := bias_bounds
  rw [div_lt_iff₀ grid_pos] at hl
  rw [lt_div_iff₀ grid_pos] at hh
  simpa only [bias,Box.Holds,Int.cast_natCast,Int.cast_add,Int.cast_one] using And.intro hl.le hh.le

theorem root_holds : root.Holds (√2) := by
  obtain ⟨hl,hh⟩ := root_bounds
  rw [div_lt_iff₀ grid_pos] at hl
  rw [lt_div_iff₀ grid_pos] at hh
  simpa only [root,Box.Holds,Int.cast_natCast,Int.cast_add,Int.cast_one] using And.intro hl.le hh.le

theorem unit_holds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : interval01.Holds x := by
  simp only [Box.Holds,interval01,Int.cast_zero,Int.cast_natCast]
  exact ⟨mul_nonneg hx.1 grid_pos.le,mul_le_of_le_one_left grid_pos.le hx.2⟩

theorem approx_holds {x : ℝ} {k i : ℕ} (h : |x-value k i| ≤ 1/10^63) :
    (approx k i).Holds x := by
  have ha (p : ℕ × ℕ) : (Box.point ((p.1:ℤ)-p.2)).Holds (ungrid p) := by
    simpa only [Int.cast_sub,Int.cast_natCast,ungrid] using point_holds ((p.1:ℤ)-p.2)
  refine (ha _).widen ?_
  rw [show (↑((10:ℤ)^37):ℝ)/S = 1/10^63 by norm_num [S]]
  exact h

theorem center_abs (i : ℤ) : |(i:ℝ)/S| = center i.natAbs := by
  rw [abs_div,abs_of_pos grid_pos,center,← Int.cast_natCast i.natAbs,Int.natCast_natAbs,Int.cast_abs]

def pdfAt (i : ℤ) : Box :=
  if i.natAbs ≤ 12*S then bias.divNat 2 * approx 0 i.natAbs else interval01

def QAt (i : ℤ) : Box :=
  if i.natAbs ≤ 12*S then frac 1 2-bias.divNat 2 * Box.point i * approx 2 i.natAbs else interval01

theorem half_bias : (bias.divNat 2).Holds (capBiasUnit/2) := by
  simpa using bias_holds.divNat (show 0 < 2 by decide)

theorem half_holds : (frac 1 2).Holds (1/2) := by
  simpa using frac_holds 1 (show 0 < 2 by decide)

theorem pdfAt_holds (i : ℤ) : (pdfAt i).Holds (phi (i/S)) := by
  rw [pdfAt];split
  · rw [bell_signed,center_abs]
    exact half_bias.mul (approx_holds (bell_value ‹_›))
  exact unit_holds ⟨(phi_pos _).le,phi_unit _⟩

theorem QAt_holds (i : ℤ) : (QAt i).Holds (Q (i/S)) := by
  rw [QAt];split
  · obtain ⟨v,hv,he⟩ := area_identity (center_abs i) (area_value ‹_›)
    rw [he]
    exact half_holds.sub ((half_bias.mul (point_holds i)).mul (approx_holds hv))
  have hh (x : ℝ) : Q x ≤ 1 := by linarith only [standardG_tail_symmetry x,Q_pos (-x)]
  exact unit_holds ⟨(Q_pos _).le,hh _⟩

def pdf (a : Box) := (pdfAt a.lo).widen (a.hi-a.lo)
def tail (a : Box) := (QAt a.lo).widen (a.hi-a.lo)

theorem Box.Holds.pdf {a : Box} {x : ℝ} (h : a.Holds x) :
    (QuadCheck.pdf a).Holds (phi x) := (pdfAt_holds _).widen ((phi_change _ _).trans h.width)

theorem Box.Holds.tail {a : Box} {x : ℝ} (h : a.Holds x) :
    (QuadCheck.tail a).Holds (Q x) := (QAt_holds _).widen ((Q_change _ _).trans h.width)

end QuadCheck

end
end V8.RealModel
