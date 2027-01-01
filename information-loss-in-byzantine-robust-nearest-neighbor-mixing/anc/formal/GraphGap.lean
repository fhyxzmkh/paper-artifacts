import GraphCollision
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I]

theorem report_gap (k : ℕ) (D F : Sq I) (c s x y z a b d : ℝ) (hs : s^2=1)
    (h : x^2+y^2+z^2=1) (g : a^2+b^2+d^2=1) :
    let e := energy (report k D c s x y z - report k F c s a b d)
    energy (D-F) ≤ e ∧ e ≤ energy (D-F) + 16*k*c^2 := by
  dsimp only
  rw [report_diff,report_energy _ _ _ _ _ _ _ hs]
  have up : (x-a)^2+(y-b)^2+(z-d)^2 ≤ 4 := by
    nlinarith [sq_nonneg (x+a),sq_nonneg (y+b),sq_nonneg (z+d)]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 4*(k:ℝ)*c^2)).trans_eq (by ring)

def tileScale (k : ℕ) (t : ℝ) : ℝ := t/(2*Real.sqrt k)

theorem tile_budget (k : ℕ) (hk : 0 < k) (t : ℝ) :
    16*k*(tileScale k t)^2 = 4*t^2 := by
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold tileScale
  rw [div_pow,mul_pow,Real.sq_sqrt p.le]
  field_simp
  ring

theorem cutoff_preserved (k : ℕ) (hk : 0 < k) (t s : ℝ) (hs : s^2=1)
    (D F G : Sq I) (x y z a b d u v w : ℝ)
    (h : x^2+y^2+z^2=1) (g : a^2+b^2+d^2=1) (l : u^2+v^2+w^2=1)
    (gap : energy (D-F) + 8*t^2 ≤ energy (D-G)) :
    let R := fun M => report k M (tileScale k t) s
    energy (R D x y z - R F a b d) + 4*t^2 ≤ energy (R D x y z - R G u v w) := by
  have p := (report_gap k D F (tileScale k t) s x y z a b d hs h g).2
  rw [tile_budget k hk] at p
  have q := (report_gap k D G (tileScale k t) s x y z u v w hs h l).1
  dsimp only
  linarith
end NNM
