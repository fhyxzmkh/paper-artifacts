import V8Math.OrthoBlock

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : J → I → ℝ} {B : K → I → ℝ}

def PerpBlocks (A : J → I → ℝ) (B : K → I → ℝ) :=
  ∀ j k, rowRead (A j) (B k) = 0

def joinVector (x y : I → ℝ) : I ⊕ I → ℝ := Sum.elim x y

theorem rowRead_join (a b x y : I → ℝ) :
    rowRead (joinVector a b) (joinVector x y) = rowRead a x+rowRead b y := by
  rw [rowRead,Fintype.sum_sum_type]
  rfl

omit [Fintype J] in
theorem PerpBlocks.silent (h : PerpBlocks A B) (w : K → ℝ) :
    SilentAt A (rowMix B w) := by
  intro j
  rw [rowRead_symm,rowRead_mix]
  have hz : (fun k => rowRead (B k) (A j)) = fun _ => 0 :=
    funext fun k => (rowRead_symm _ _).trans (h j k)
  rw [hz]
  simp [rowRead]

omit [Fintype J] [Fintype K] in
theorem PerpBlocks.transpose (h : PerpBlocks A B) : PerpBlocks B A :=
  fun k j => (rowRead_symm _ _).trans (h j k)

theorem PerpBlocks.off (h : PerpBlocks A B) (w : J → ℝ) (z : K → ℝ) :
    rowRead (rowMix A w) (rowMix B z) = 0 := (h.silent z).span w

theorem PerpBlocks.cross (h : PerpBlocks A B) (i : I) :
    rowRead (projectionRow B i) (leftoverRow A i) = leverage B i := by
  rw [leftoverRow,rowRead_snd_sub,rowRead_symm (projectionRow B i) (unitRow i),
    rowRead_unit,projectionRow_diag,projectionRow,h.transpose.off,sub_zero]

theorem PerpBlocks.rest (h : PerpBlocks A B) (i : I) (x : I → ℝ) :
    rowRead (projectionRow B i) (spanPart A x) = 0 := h.transpose.off _ _

def postRow (A : J → I → ℝ) (i : I) (r s : ℝ) :=
  joinVector (r • leftoverRow A i) (s • unitRow i)
def gainRow (B : K → I → ℝ) (i : I) (r : ℝ) :=
  joinVector (r • projectionRow B i) 0

theorem postRow_norm (h : OrthoBlock A) (i : I) {r s : ℝ} (hrs : r^2+s^2=1) :
    rowRead (postRow A i r s) (postRow A i r s) = 1-r^2*leverage A i := by
  classical
  rw [postRow,rowRead_join,rowRead_scale,rowRead_snd_scale,rowRead_scale,rowRead_snd_scale,
    h.leftover_norm,rowRead_unit]
  simp only [unitRow,ite_true]
  linarith only [hrs]

theorem gainRow_norm (h : OrthoBlock B) (i : I) (r : ℝ) :
    rowRead (gainRow B i r) (gainRow B i r) = r^2*leverage B i := by
  rw [gainRow,rowRead_join,rowRead_scale,rowRead_snd_scale,h.projection_norm]
  simp [rowRead,sq,mul_assoc]

theorem gainRow_cross (h : PerpBlocks A B) (i : I) (r s : ℝ) :
    rowRead (gainRow B i r) (postRow A i r s) = r^2*leverage B i := by
  rw [gainRow,postRow,rowRead_join,rowRead_scale,rowRead_snd_scale,h.cross]
  simp [rowRead,sq,mul_assoc]

theorem postRow_positive (h : OrthoBlock A) (i : I) {r : ℝ} (hr : r^2 < 1) :
    0 < 1-r^2*leverage A i :=
  sub_pos.mpr ((mul_le_of_le_one_right (sq_nonneg _) (h.leverage_bound i)).trans_lt hr)

end
end V8.RealModel
