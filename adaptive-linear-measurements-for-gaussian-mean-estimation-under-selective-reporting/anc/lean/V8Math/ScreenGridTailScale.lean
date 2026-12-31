import V8Math.ScreenGridScanQuantiles

open V8.RealModel.QuadCheck
set_option autoImplicit false
namespace V8.RealModel.ScreenGrid

def smallTailScale : ℕ := 10^30
def tailInflation : ℕ := 10^70

theorem tailInflation_pos : 0 < tailInflation := by decide +kernel
theorem scale_inflates : tailInflation*smallTailScale = S := by decide +kernel

def inflateTailBox (box : Box) : Box :=
  ⟨(tailInflation:ℤ)*box.lo,(tailInflation:ℤ)*box.hi⟩

def inflateTail (tail : ℤ → Box) (x : ℤ) : Box := inflateTailBox (tail x)

def SmallTailHolds (box : Box) (x : ℝ) : Prop :=
  (box.lo:ℝ) ≤ x*smallTailScale ∧ x*smallTailScale ≤ box.hi

def downTailBox (box : Box) : Box := box.divNat tailInflation

private theorem expanded_tail_scale : (tailInflation:ℝ)*smallTailScale = S := by
  exact_mod_cast scale_inflates

theorem SmallTailHolds.inflate {box : Box} {x : ℝ} (h : SmallTailHolds box x) :
    (inflateTailBox box).Holds x := by
  change ((tailInflation:ℤ)*box.lo:ℤ) ≤ x*S ∧ x*S ≤ ((tailInflation:ℤ)*box.hi:ℤ)
  push_cast
  rw [← expanded_tail_scale,show x*((tailInflation:ℝ)*smallTailScale) =
    (tailInflation:ℝ)*(x*smallTailScale) by ring]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩

theorem downTailBox_holds {box : Box} {x : ℝ} (h : box.Holds x) :
    SmallTailHolds (downTailBox box) x := by
  have e : x/(tailInflation:ℝ)*S = x*smallTailScale := by
    rw [← expanded_tail_scale,← mul_assoc,div_mul_cancel₀]
    exact (Nat.cast_pos.mpr tailInflation_pos : 0 < (tailInflation:ℝ)).ne'
  simpa only [Box.Holds,SmallTailHolds,downTailBox,e] using h.divNat tailInflation_pos

end V8.RealModel.ScreenGrid

