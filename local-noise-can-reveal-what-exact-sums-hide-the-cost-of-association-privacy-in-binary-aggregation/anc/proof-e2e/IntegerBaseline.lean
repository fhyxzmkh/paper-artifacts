import LatticeLaw

set_option autoImplicit false
noncomputable section
namespace Preprint.Lattice
open Paper
variable {T n : ℕ} {q ε : ℝ}

def encode (x : Row T) : Point T := fun t => if x t then 1 else -1
def channel (ε : ℝ) (x : Row T) (y : Point T) :=
  law (Real.exp (-ε/2)) (y - encode x)

theorem channelMass (he : 0 < ε) (x : Row T) : HasSum (channel ε x) 1 := by
  have h := normalized (T:=T) (Real.exp_pos (-ε/2)) (Real.exp_lt_one_iff.mpr (by linarith))
  exact (Equiv.subRight (encode x)).hasSum_iff.mpr h

theorem sensitivity (x x' : Row T) (y : Point T) :
    rad (y - encode x') ≤ rad (y - encode x) + 2 := by
  refine Finset.sup_le fun i hi => ?_
  have hh : ((y - encode x) i).natAbs ≤ rad (y - encode x) :=
    Finset.le_sup (f:=fun j => ((y - encode x) j).natAbs) hi
  simp only [Pi.sub_apply, encode] at *
  split_ifs at * <;> omega

theorem privateRow (he : 0 < ε) (x x' : Row T) (y : Point T) :
    channel ε x y ≤ Real.exp ε * channel ε x' y := by
  have hl := Real.exp_lt_one_iff.mpr (show -ε/2 < 0 by linarith)
  have h := Apos T (Real.exp_pos _) hl
  have hl' : 0 < 1 - Real.exp (-ε/2) := by linarith
  unfold channel law weight
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  have hs : (rad (y - encode x') : ℝ) ≤ (rad (y - encode x) : ℝ) + 2 := by
    exact_mod_cast sensitivity x x' y
  gcongr
  nlinarith

def release (x : Paper.Matrix n T) (z : Fin n → Point T) : Point T :=
  fun t => ∑ i, (encode (x i) + z i) t

theorem shift (x : Paper.Matrix n T) (z : Fin n → Point T) (t : Fin T) :
    release x z t = signSums x t + ∑ i, z i t := by
  simp [release, encode, signSums, Finset.sum_add_distrib]

theorem exactHiding (x x' : Paper.Matrix n T) (hx : counts x = counts x')
    (z : Fin n → Point T) : release x z = release x' z := by
  funext t
  rw [shift, shift, (signSums_eq_iff_counts_eq x x').mpr hx]

def estimate (n : ℕ) (s : Point T) (t : Fin T) : ℝ := (1 + (s t:ℝ) / n) / 2

theorem mse (hn : 0 < n) (x : Paper.Matrix n T) (t : Fin T) (hq : 0 < q) (hl : q < 1) :
    HasSum (fun z => iid (law q) z * (estimate n (release x z) t - fractionPos x t)^2)
      ((A (T+2) q / A T q - 1) / (48*n)) := by
  have hm := (moments (normalized hq hl) (f:=fun z : Point T => (z t : ℝ))
    (centered hq hl t) (second hq hl t) n).2
  have hn' : (n:ℝ) ≠ 0 := by positivity
  convert hm.div_const (4*(n:ℝ)^2) using 1
  · funext z
    unfold estimate fractionPos total
    rw [shift, signSums_eq_countPos]
    push_cast
    field_simp
    ring
  · field_simp
    ring

theorem integerBaseline (he : 0 < ε) (hn : 0 < n) (T : ℕ) :
    let q := Real.exp (-ε/2)
    (∀ x : Row T, HasSum (channel ε x) 1) ∧
    (∀ (x x' : Row T) y, 0 < channel ε x y ∧ channel ε x y ≤ Real.exp ε * channel ε x' y) ∧
    HasSum (iid (law (T:=T) q) (n:=n)) 1 ∧
    (∀ (x x' : Paper.Matrix n T), counts x = counts x' → release x = release x') ∧
    ∀ (x : Paper.Matrix n T) (t : Fin T),
      HasSum (fun z => iid (law q) z * (estimate n (release x z) t - fractionPos x t)^2)
        ((A (T+2) q / A T q - 1) / (48*n)) := by
  have hq := Real.exp_pos (-ε/2)
  have hl := Real.exp_lt_one_iff.mpr (show -ε/2 < 0 by linarith)
  refine ⟨channelMass he, fun x x' y => ⟨positive hq hl _,privateRow he x x' y⟩, ?_,
    fun x x' h => funext (exactHiding x x' h), fun x t => mse hn x t hq hl⟩
  simpa using mass (normalized (T:=T) hq hl) n

end Preprint.Lattice
