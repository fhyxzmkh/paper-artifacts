import BatchMean
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal
namespace Polar
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

def resAt (q : Policy E) (n : ℕ) (x : E) := (play q n).R ((play q n).hist x)
def probeAt (q : Policy E) (n : ℕ) (x : E) := q.query n ((play q n).hist x)
def fresh (q : Policy E) (n : ℕ) (x z : E) := est (play q n) x + resAt q n x z
def blockFixed (q : Policy E) (s t : ℕ) :=
  ∀ x y, (play q s).hist y = (play q s).hist x →
    ∀ j < t, probeAt q j y = probeAt q j x

lemma res_id (q : Policy E) (n : ℕ) (x z : E) :
    resAt q n x (resAt q n x z) = resAt q n x z := (play q n).idem _ _

lemma res_sym (q : Policy E) (n : ℕ) (x u v : E) :
    ⟪resAt q n x u,v⟫_ℝ = ⟪u,resAt q n x v⟫_ℝ := (play q n).symm _ _ _

lemma est_eq (q : Policy E) (n : ℕ) (x : E) :
    est (play q n) x = x - resAt q n x x := by
  have h : x - est (play q n) x = resAt q n x x := (play q n).res x
  rw [← h];abel

theorem fresh_history (q : Policy E) (s : ℕ) (x z : E) :
    (play q s).hist (fresh q s x z) = (play q s).hist x := by
  have hz (w : E) (i : ℕ) (hi : i < s) : ⟪probeAt q i x,resAt q s x w⟫_ℝ = 0 :=
    (residual_geometry q s x _).mp (res_id q s x w) i hi
  suffices ∀ j ≤ s, (play q j).hist (fresh q s x z) = (play q j).hist x from this s le_rfl
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro h
    rw [play_answer,play_answer,ih (Nat.le_of_succ_le h)]
    congr 1
    change ⟪probeAt q j x, _⟫_ℝ = _
    rw [fresh,est_eq,inner_add_right,inner_sub_right,hz x j h,hz z j h,sub_zero,add_zero]
    rfl

theorem same_projection (q r : Policy E) (t : ℕ) (x y : E)
    (h : ∀ j < t, probeAt q j x = probeAt r j y) :
    resAt q t x = resAt r t y := by
  have fixed (w : E) : resAt q t x w = w ↔ resAt r t y w = w := by
    unfold resAt
    rw [residual_geometry,residual_geometry]
    exact forall_congr' fun j => forall_congr' fun hj => by
      change ⟪probeAt q j x,w⟫_ℝ = 0 ↔ ⟪probeAt r j y,w⟫_ℝ = 0
      rw [h j hj]
  ext u
  apply ext_inner_right ℝ
  intro v
  have a := (fixed (resAt q t x u)).mp (res_id q t x u)
  have b := (fixed (resAt r t y v)).mpr (res_id r t y v)
  calc
    _ = ⟪resAt r t y (resAt q t x u),v⟫_ℝ := by rw [a]
    _ = _ := by rw [res_sym,res_sym q,b,res_sym r]

theorem nested_res (q : Policy E) {s t : ℕ} (hst : s ≤ t) (x z : E) :
    resAt q t x (resAt q s x z) = resAt q t x z := by
  have h (w : E) : resAt q s x (resAt q t x w) = resAt q t x w :=
    (residual_geometry q s x _).mpr fun j hj =>
      (residual_geometry q t x _).mp (res_id q t x w) j (hj.trans_le hst)
  apply ext_inner_right ℝ
  intro w
  rw [res_sym,res_sym q s,h,res_sym]

def jump (q : Policy E) (s t : ℕ) (x : E) := resAt q s x - resAt q t x

theorem after_fresh (q : Policy E) {s t : ℕ} (hst : s ≤ t) (fixed : blockFixed q s t)
    (x z : E) :
    est (play q t) (fresh q s x z) = est (play q s) x + jump q s t x z := by
  have h := same_projection q q t (fresh q s x z) x (fixed x _ (fresh_history q s x z))
  rw [est_eq,h,fresh,est_eq,map_add,map_sub,nested_res q hst,nested_res q hst,
    jump,diff_apply]
  abel

def frozen (q : Policy E) (x : E) : Policy E where
  query j _ := probeAt q j x
  meas _ := measurable_const

theorem jump_le (q : Policy E) {s t : ℕ} (hst : s ≤ t) (x z : E) :
    ‖jump q s t x z‖ ≤ ‖est (play (frozen q x) t) z‖ := by
  have h : resAt (frozen q x) t z = resAt q t x :=
    same_projection _ _ _ _ _ (fun _ _ => rfl)
  rw [est_eq,h]
  let w := z - resAt q t x z
  have he : jump q s t x z = resAt q s x w := by
    unfold w jump
    rw [diff_apply,map_sub]
    have a : resAt q s x (resAt q t x z) = resAt q t x z :=
      (residual_geometry q s x _).mpr fun i hi =>
        (residual_geometry q t x _).mp (res_id q t x z) i (hi.trans_le hst)
    rw [a]
  rw [he]
  have heq : ⟪resAt q s x w,w⟫_ℝ = ‖resAt q s x w‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← res_sym q s x (resAt q s x w),res_id]
  have hb := real_inner_le_norm (resAt q s x w) w
  change _ ≤ ‖w‖
  nlinarith [norm_nonneg w]

end
end Polar

#print axioms Polar.res_id
#print axioms Polar.res_sym
#print axioms Polar.est_eq
#print axioms Polar.fresh_history
#print axioms Polar.same_projection
#print axioms Polar.nested_res
#print axioms Polar.after_fresh
#print axioms Polar.jump_le
