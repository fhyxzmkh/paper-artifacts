import V8Math.QuadAccuracy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

structure Box where
  lo : ℤ
  hi : ℤ

def Box.Holds (a : Box) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x*S ∧ x*S ≤ a.hi
def Box.point (i : ℤ) : Box := ⟨i,i⟩
def Box.whole (i : ℤ) : Box := .point (i*S)
def Box.divNat (a : Box) (d : ℕ) : Box := ⟨a.lo/d,-((-a.hi)/d)⟩
def frac (i : ℤ) (d : ℕ) := (Box.whole i).divNat d

instance (n : ℕ) : OfNat Box n := ⟨Box.whole n⟩
instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Sub Box := ⟨fun a b => a+ -b⟩

def Box.product (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

instance : Mul Box := ⟨fun a b => (a.product b).divNat S⟩

variable {a b : Box} {x y : ℝ}

theorem point_holds (i : ℤ) : (Box.point i).Holds (i/S) := by
  rw [Box.Holds,div_mul_cancel₀ _ grid_pos.ne']
  exact ⟨le_rfl,le_rfl⟩

theorem whole_holds (i : ℤ) : (Box.whole i).Holds i := by
  simp [Box.Holds,Box.whole,Box.point]

theorem nat_holds (n : ℕ) : (Box.whole n).Holds n := by
  simpa using whole_holds n

theorem Box.Holds.neg (h : a.Holds x) : (-a).Holds (-x) := by
  change (↑(-a.hi):ℝ) ≤ -x*S ∧ -x*S ≤ ↑(-a.lo)
  simpa only [Int.cast_neg,neg_mul,neg_le_neg_iff] using And.intro h.2 h.1

theorem Box.Holds.add (h : a.Holds x) (k : b.Holds y) : (a+b).Holds (x+y) := by
  change (↑(a.lo+b.lo):ℝ) ≤ (x+y)*S ∧ (x+y)*S ≤ ↑(a.hi+b.hi)
  rw [Int.cast_add,Int.cast_add,add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Box.Holds.sub (h : a.Holds x) (k : b.Holds y) : (a-b).Holds (x-y) := h.add k.neg

theorem grid_floor (i : ℤ) {d : ℕ} (hd : 0 < d) : (↑(i/(d:ℤ)):ℝ) ≤ (i:ℝ)/d := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Int.ediv_mul_le i (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0)

theorem Box.Holds.divNat (h : a.Holds x) {d : ℕ} (hd : 0 < d) :
    (a.divNat d).Holds (x/d) := by
  rw [Box.Holds,div_mul_eq_mul_div]
  constructor
  · exact (grid_floor _ hd).trans (div_le_div_of_nonneg_right h.1 (by positivity))
  change x*S/d ≤ (↑(-(-a.hi/(d:ℤ))):ℝ)
  rw [Int.cast_neg,le_neg,← neg_div]
  apply (grid_floor _ hd).trans
  rw [Int.cast_neg]
  exact div_le_div_of_nonneg_right (neg_le_neg h.2) (by positivity)

theorem frac_holds (i : ℤ) {d : ℕ} (hd : 0 < d) : (frac i d).Holds (i/d) :=
  (whole_holds i).divNat hd

end QuadCheck

end
end V8.RealModel
