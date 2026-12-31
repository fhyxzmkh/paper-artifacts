import V8Math.RoundDepth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Iterate

open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section

/-- At a node of size 2^a the concentration parameter is t²/2^a. -/
def treeNodeScale (t : ℝ) (a : ℕ) : ℝ := t^2/(2:ℝ)^a

def treeSplitPower (t γ : ℝ) (a : ℕ) : ℕ := min a ⌊γ*treeNodeScale t a⌋₊

def treeNextPower (t γ : ℝ) (a : ℕ) : ℕ := a-treeSplitPower t γ a

def treePowerAt (t γ : ℝ) (a j : ℕ) : ℕ := (treeNextPower t γ)^[j] a

def treeInitialPower (l : ℕ) (t D : ℝ) : ℕ := Nat.log2 ⌊max 1 (roundWeight l t/D)⌋₊

theorem treeInitialPower_bounds (l : ℕ) (t D : ℝ) :
    (2:ℝ)^treeInitialPower l t D ≤ max 1 (roundWeight l t/D) ∧
      max 1 (roundWeight l t/D) < (2:ℝ)^(treeInitialPower l t D+1) := by
  let x := max 1 (roundWeight l t/D)
  have hx : 1 ≤ x := le_max_left _ _
  have hp : ⌊x⌋₊ ≠ 0 := by
    intro hz
    have hf := Nat.lt_floor_add_one x
    simp only [hz,Nat.cast_zero,zero_add] at hf
    exact hf.not_ge hx
  have h₁ : (2:ℝ)^Nat.log2 ⌊x⌋₊ ≤ (⌊x⌋₊:ℝ) := by
    exact_mod_cast Nat.log2_self_le hp
  have h₂ : (⌊x⌋₊:ℝ)+1 ≤ (2:ℝ)^(Nat.log2 ⌊x⌋₊+1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_log2_self (n := ⌊x⌋₊))
  exact ⟨h₁.trans (Nat.floor_le (zero_le_one.trans hx)),(Nat.lt_floor_add_one x).trans_le h₂⟩

theorem treeBranching_eq (t γ : ℝ) (a : ℕ) :
    (2:ℕ)^treeSplitPower t γ a = min (2^a) (2^⌊γ*treeNodeScale t a⌋₊) := by
  rcases le_total a ⌊γ*treeNodeScale t a⌋₊ with h|h
  · rw [treeSplitPower,min_eq_left h,min_eq_left (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) h)]
  · rw [treeSplitPower,min_eq_right h,min_eq_right (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) h)]

theorem treeChild_sizes (t γ : ℝ) (a : ℕ) :
    (2:ℕ)^treeNextPower t γ a * (2:ℕ)^treeSplitPower t γ a = 2^a := by
  have hs : treeSplitPower t γ a ≤ a := min_le_left _ _
  rw [← pow_add,treeNextPower,Nat.sub_add_cancel hs]

theorem treeNodeScale_next (t γ : ℝ) (a : ℕ) :
    treeNodeScale t (treeNextPower t γ a) = treeNodeScale t a * (2:ℝ)^treeSplitPower t γ a := by
  have he : (2:ℝ)^treeNextPower t γ a * (2:ℝ)^treeSplitPower t γ a = 2^a := by
    exact_mod_cast treeChild_sizes t γ a
  unfold treeNodeScale
  rw [← he]
  have h₁ : (2:ℝ)^treeNextPower t γ a ≠ 0 := by positivity
  have h₂ : (2:ℝ)^treeSplitPower t γ a ≠ 0 := by positivity
  field_simp

theorem treeSplitPower_pos {t γ : ℝ} {a : ℕ} (ha : 0 < a) (hscale : 1 ≤ γ*treeNodeScale t a) :
    0 < treeSplitPower t γ a := by
  apply lt_min ha
  by_contra! hz
  have h := Nat.lt_floor_add_one (γ*treeNodeScale t a)
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_add] at h
  exact h.not_ge hscale

theorem treePowerAt_le (t γ : ℝ) (a j : ℕ) : treePowerAt t γ a j ≤ a := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [treePowerAt,Function.iterate_succ_apply']
    exact (Nat.sub_le _ _).trans ih

private theorem treePowerAt_zero (t γ : ℝ) (j : ℕ) : treePowerAt t γ 0 j = 0 :=
  Function.iterate_fixed (f := treeNextPower t γ) (Nat.zero_sub _) j

/-- If a split leaves nonsingleton children, the next score covers one fewer feedback level. -/
theorem treeNextPower_growth {t γ D : ℝ} {a l : ℕ} (ht : 1 ≤ t) (hγ : 0 < γ) (hD : 1 ≤ D)
    (hscale : 2 ≤ γ*D*log 2) (hy : D*depthAt (l+1) t ≤ treeNodeScale t a)
    (ha : treeNextPower t γ a ≠ 0) :
    D*depthAt l t ≤ treeNodeScale t (treeNextPower t γ a) := by
  let y := treeNodeScale t a
  let d := depthAt (l+1) t
  let f := ⌊γ*y⌋₊
  have hposD : 0 < D := zero_lt_one.trans_le hD
  have hd : 1 ≤ d := depthAt_one _ ht
  have hyD : D ≤ y := (le_mul_of_one_le_right hposD.le hd).trans hy
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hl1 : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hγD := (show 2 ≤ γ*D from
    hscale.trans (mul_le_of_le_one_right (by positivity) hl1))
  have hf : 2 ≤ γ*y := hγD.trans (mul_le_mul_of_nonneg_left hyD hγ.le)
  have hflo : γ*y/2 ≤ (f:ℝ) := by linarith [Nat.lt_floor_add_one (γ*y)]
  have hs : treeSplitPower t γ a = f := by
    change min a f = f
    have hh : a - min a f ≠ 0 := ha
    omega
  have hlog : d ≤ (f:ℝ)*log 2 := by
    calc
      d = 1*d := (one_mul _).symm
      _ ≤ (γ*D*log 2/2)*d := mul_le_mul_of_nonneg_right (by linarith only [hscale]) (zero_le_one.trans hd)
      _ = (γ*(D*d)/2)*log 2 := by ring
      _ ≤ (γ*y/2)*log 2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy hγ.le) (by norm_num)) hl.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hflo hl.le
  have hprev : depthAt l t ≤ exp d := by
    calc
      _ = exp (log (depthAt l t)) := (exp_log (zero_lt_one.trans_le (depthAt_one l ht))).symm
      _ ≤ _ := exp_le_exp.mpr (le_max_right _ _)
  calc
    D*depthAt l t ≤ D*exp d := mul_le_mul_of_nonneg_left hprev hposD.le
    _ ≤ y*exp ((f:ℝ)*log 2) := mul_le_mul hyD (exp_le_exp.mpr hlog) (exp_pos _).le
      (hposD.le.trans hyD)
    _ = _ := by rw [treeNodeScale_next,hs,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]

theorem treePowerAt_finishes {t γ D : ℝ} {l a : ℕ} (ht : 1 ≤ t) (hγ : 0 < γ) (hD : 1 ≤ D)
    (hscale : 2 ≤ γ*D*log 2) (hi : D*depthAt l t ≤ treeNodeScale t a) :
    treePowerAt t γ a l = 0 := by
  induction l generalizing a with
  | zero =>
    change a = 0
    by_contra ha
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hpow : 1 < (2:ℝ)^a := one_lt_pow₀ (by norm_num) ha
    have hlt : treeNodeScale t a < t^2 :=
      (div_lt_iff₀ (by positivity)).mpr (lt_mul_of_one_lt_right (sq_pos_of_pos ht0) hpow)
    have hle : t^2 ≤ D*t^2 := le_mul_of_one_le_left (sq_nonneg t) hD
    exact hlt.not_ge (hle.trans hi)
  | succ l ih =>
    rw [treePowerAt,Function.iterate_succ_apply]
    change treePowerAt t γ (treeNextPower t γ a) l = 0
    by_cases h : treeNextPower t γ a = 0
    · rw [h,treePowerAt_zero]
    · exact ih (treeNextPower_growth ht hγ hD hscale hi h)

theorem treeInitialPower_finishes {t γ D : ℝ} (l : ℕ) (ht : 1 ≤ t) (hγ : 0 < γ) (hD : 1 ≤ D)
    (hscale : 2 ≤ γ*D*log 2) :
    treePowerAt t γ (treeInitialPower l t D) l = 0 := by
  let a := treeInitialPower l t D
  by_cases ha : a = 0
  · change treePowerAt t γ a l = 0
    rw [ha,treePowerAt_zero]
  have hb := (treeInitialPower_bounds l t D).1
  have hp : 1 < (2:ℝ)^a := one_lt_pow₀ (by norm_num) ha
  have hs : (2:ℝ)^a ≤ roundWeight l t/D := (le_max_iff.mp hb).resolve_left hp.not_ge
  have hd := zero_lt_one.trans_le (depthAt_one l ht)
  have hD0 := zero_lt_one.trans_le hD
  rw [roundWeight,div_div,le_div_iff₀ (mul_pos hd hD0)] at hs
  apply treePowerAt_finishes ht hγ hD hscale
  unfold treeNodeScale
  rw [le_div_iff₀ (by positivity)]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hs

theorem treeExample_finishes {t D : ℝ} (l : ℕ) (ht : 1 ≤ t) (hD : 16384 ≤ D) :
    treePowerAt t (1/4096) (treeInitialPower l t D) l = 0 := by
  apply treeInitialPower_finishes l ht (by norm_num) (by linarith [hD])
  have hlog : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc
    2 ≤ ((1:ℝ)/4096)*D*(1/2) := by linarith [hD]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

def treeLevelNodes (t γ : ℝ) (a j : ℕ) : ℕ := 2^(a-treePowerAt t γ a j)

theorem treeLevelNodes_mul_size (t γ : ℝ) (a j : ℕ) :
    treeLevelNodes t γ a j * (2:ℕ)^treePowerAt t γ a j = 2^a := by
  rw [treeLevelNodes,← pow_add,Nat.sub_add_cancel (treePowerAt_le t γ a j)]

theorem treeLevelNodes_next (t γ : ℝ) (a j : ℕ) :
    treeLevelNodes t γ a (j+1) =
      treeLevelNodes t γ a j * 2^treeSplitPower t γ (treePowerAt t γ a j) := by
  let p := treePowerAt t γ a j
  have he : treePowerAt t γ a (j+1) = p-treeSplitPower t γ p :=
    Function.iterate_succ_apply' _ _ _
  have hp : p ≤ a := treePowerAt_le t γ a j
  have hs : treeSplitPower t γ p ≤ p := min_le_left _ _
  unfold treeLevelNodes
  rw [he,← pow_add]
  congr 1
  change a-(p-treeSplitPower t γ p) = a-p+treeSplitPower t γ p
  omega

theorem treeNodeScale_eq_levelNodes (t γ : ℝ) (a j : ℕ) :
    treeNodeScale t (treePowerAt t γ a j) = t^2*(treeLevelNodes t γ a j)/(2:ℝ)^a := by
  have he : (treeLevelNodes t γ a j:ℝ)*(2:ℝ)^treePowerAt t γ a j = (2:ℝ)^a := by
    exact_mod_cast treeLevelNodes_mul_size t γ a j
  have hd : (treeLevelNodes t γ a j:ℝ) ≠ 0 := by unfold treeLevelNodes; positivity
  unfold treeNodeScale
  rw [← he]
  field_simp

theorem treeNodeScale_antitone (t : ℝ) : Antitone (treeNodeScale t) := by
  intro a b hab
  exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)

theorem treeNodeScale_geometric {t γ D : ℝ} {a j : ℕ} (hγ : 0 ≤ γ) (hD : D ≤ treeNodeScale t a)
    (hpass : 1 ≤ γ*D) (hnode : treePowerAt t γ a j ≠ 0) :
    (2:ℝ)^j*D ≤ treeNodeScale t (treePowerAt t γ a j) := by
  induction j with
  | zero => simpa only [pow_zero,one_mul,treePowerAt,Function.iterate_zero_apply] using hD
  | succ j ih =>
    let p := treePowerAt t γ a j
    have he : treePowerAt t γ a (j+1) = treeNextPower t γ p := Function.iterate_succ_apply' _ _ _
    have hp : p ≠ 0 := by
      intro hz
      apply hnode
      rw [he,hz]
      exact Nat.zero_sub _
    have hy : D ≤ treeNodeScale t p := hD.trans (treeNodeScale_antitone t (treePowerAt_le t γ a j))
    have hs := treeSplitPower_pos (Nat.pos_of_ne_zero hp) (hpass.trans (mul_le_mul_of_nonneg_left hy hγ))
    have hchild : (2:ℝ) ≤ (2:ℝ)^treeSplitPower t γ p := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt hs)
    calc
      (2:ℝ)^(j+1)*D = ((2:ℝ)^j*D)*2 := by rw [pow_succ]; ring
      _ ≤ treeNodeScale t p * (2:ℝ)^treeSplitPower t γ p :=
        mul_le_mul (ih hp) hchild (by norm_num) (div_nonneg (sq_nonneg t) (by positivity))
      _ = _ := by rw [he,treeNodeScale_next]

theorem treeInitialPower_size_le {t D : ℝ} (l : ℕ) (ht : 1 ≤ t) (hD : 1 ≤ D) :
    (2:ℝ)^treeInitialPower l t D ≤ t^2 := by
  have hd := depthAt_one l ht
  have hw : roundWeight l t ≤ t^2 := div_le_self (sq_nonneg t) hd
  have hw0 : 0 ≤ roundWeight l t := div_nonneg (sq_nonneg t) (zero_le_one.trans hd)
  exact (treeInitialPower_bounds l t D).1.trans
    (max_le (one_le_pow₀ ht) ((div_le_self hw0 hD).trans hw))

theorem treeLevelNodes_next_upper {t γ : ℝ} {a j : ℕ} (hγ : 0 ≤ γ) (hb : (2:ℝ)^a ≤ t^2) :
    (treeLevelNodes t γ a (j+1):ℝ) ≤ treeNodeScale t (treePowerAt t γ a j) *
      exp (γ*treeNodeScale t (treePowerAt t γ a j)*log 2) := by
  let p := treePowerAt t γ a j
  let y := treeNodeScale t p
  let d : ℝ := treeLevelNodes t γ a j
  have hy : 0 ≤ y := div_nonneg (sq_nonneg t) (by positivity)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hcount : d ≤ y := by
    calc
      d = (2:ℝ)^a*d/(2:ℝ)^a := by field_simp
      _ ≤ t^2*d/(2:ℝ)^a := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb hd) (by positivity)
      _ = y := (treeNodeScale_eq_levelNodes t γ a j).symm
  have hflo : (treeSplitPower t γ p:ℝ) ≤ γ*y :=
    (show (treeSplitPower t γ p:ℝ) ≤ (⌊γ*y⌋₊:ℝ) from
      by exact_mod_cast (min_le_right p ⌊γ*y⌋₊)).trans (Nat.floor_le (mul_nonneg hγ hy))
  have hchildren : (2:ℝ)^treeSplitPower t γ p ≤ exp (γ*y*log 2) := by
    calc
      _ = exp ((treeSplitPower t γ p:ℝ)*log 2) := by
        rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hflo (log_nonneg (by norm_num)))
  calc
    _ = d * (2:ℝ)^treeSplitPower t γ p := by
      change (treeLevelNodes t γ a (j+1):ℝ) =
        (treeLevelNodes t γ a j:ℝ) * (2:ℝ)^treeSplitPower t γ (treePowerAt t γ a j)
      exact_mod_cast treeLevelNodes_next t γ a j
    _ ≤ _ := mul_le_mul hcount hchildren (by positivity) hy

theorem treeInitialPower_size_lower (l : ℕ) (t D : ℝ) :
    roundWeight l t/D < 2*(2:ℝ)^treeInitialPower l t D := by
  calc
    _ ≤ max 1 (roundWeight l t/D) := le_max_right _ _
    _ < (2:ℝ)^(treeInitialPower l t D+1) := (treeInitialPower_bounds l t D).2
    _ = _ := by rw [pow_succ,mul_comm]

end
end V8.RealModel
