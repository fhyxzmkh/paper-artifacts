import V8Math.ScreenGridBernstein
import V8Math.QuadGrid

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
namespace ScreenGrid

def gainScale : ℕ := 10^16

def gainNodeNumerator (r cap i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r+1),
    min cap j*r.choose j*i^j*(1000-i)^(r-j)

def gainNode (r cap i : ℕ) : ℕ :=
  (gainNodeNumerator r cap i*gainScale)/(r*1000^r)

theorem gainNode_exact {r cap i : ℕ} (hr : 0 < r) (hi : i ≤ 1000) :
    gain r ((cap:ℝ)/r) ((i:ℝ)/1000) = (gainNodeNumerator r cap i:ℝ)/(↑r*1000^r) := by
  have hd : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [gain,bernsteinSum_eval,gainNodeNumerator,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ r := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  have hc : min ((cap:ℝ)/r) ((j:ℝ)/r) = ((min cap j:ℕ):ℝ)/r := by
    rw [Nat.cast_min,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,min_mul_of_nonneg _ _ (inv_nonneg.mpr hd.le)]
  rw [hc,Ranks.binWeight]
  push_cast
  rw [Nat.cast_sub hi,show 1-(i:ℝ)/1000 = (1000-i)/1000 by ring,div_pow,div_pow]
  norm_num only [Nat.cast_ofNat]
  have he : (1000:ℝ)^j*1000^(r-j) = 1000^r := by rw [← pow_add,Nat.add_sub_of_le hj']
  rw [← he]
  field_simp

theorem gainNode_lower {r cap i : ℕ} (hr : 0 < r) (hi : i ≤ 1000) :
    (gainNode r cap i:ℝ)/gainScale ≤ gain r ((cap:ℝ)/r) ((i:ℝ)/1000) := by
  have hden : 0 < r*1000^r := Nat.mul_pos hr (by positivity)
  have hs : 0 < (gainScale:ℝ) := by exact_mod_cast (show 0 < gainScale by decide)
  have h := (QuadCheck.floor_nat (a:=gainNodeNumerator r cap i*gainScale) hden).1
  rw [gainNode_exact hr hi]
  apply (div_le_iff₀ hs).2
  unfold gainNode
  exact h.trans_eq (by push_cast; ring)

def gainChord (r cap num den : ℕ) : ℕ :=
  let i := 1000*num/den
  let j := 1000*num%den
  if i = 1000 then gainNode r cap i
  else (gainNode r cap i*(den-j)+gainNode r cap (i+1)*j)/den

theorem gainChord_lower {r cap num den : ℕ} (hr : 0 < r) (hd : 0 < den) (hn : num ≤ den) :
    (gainChord r cap num den:ℝ)/gainScale ≤ gain r ((cap:ℝ)/r) ((num:ℝ)/den) := by
  let i := 1000*num/den
  let j := 1000*num%den
  have hi : i ≤ 1000 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).2
    exact (Nat.mul_le_mul_left 1000 hn).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) hd)
  have hj : j < den := Nat.mod_lt _ hd
  have hSum : i*den+j = 1000*num := by
    dsimp only [i,j]
    rw [mul_comm,add_comm,Nat.mod_add_div]
  have hden : 0 < (den:ℝ) := by exact_mod_cast hd
  have hsum : (i:ℝ)*den+j=1000*(num:ℝ) := by exact_mod_cast hSum
  have hscale : 0 < (gainScale:ℝ) := by exact_mod_cast (show 0 < gainScale by decide)
  unfold gainChord
  by_cases he : i = 1000
  · simp only [show 1000*num/den = 1000 from he,ite_true]
    have hcast : (i:ℝ)=1000 := by exact_mod_cast he
    have heq : (1000:ℝ)/1000=(num:ℝ)/den := by
      apply (eq_div_iff hden.ne').2
      have hJ : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
      have hn' : (num:ℝ) ≤ den := by exact_mod_cast hn
      rw [hcast] at hsum
      rw [div_self (by norm_num : (1000:ℝ) ≠ 0),one_mul]
      linarith only [hsum,hJ,hn']
    exact heq ▸ gainNode_lower hr (le_rfl : 1000 ≤ 1000)
  · have hi' : i+1 ≤ 1000 := Nat.succ_le_of_lt (lt_of_le_of_ne hi he)
    simp only [show 1000*num/den ≠ 1000 from he,ite_false]
    let a : ℝ := (den-j:ℕ)/den
    let b : ℝ := (j:ℝ)/den
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a+b=1 := by
      dsimp only [a,b]
      rw [Nat.cast_sub hj.le,← add_div]
      simp [hden.ne']
    have hmix : a*((i:ℝ)/1000)+b*((i+1:ℕ):ℝ)/1000=(num:ℝ)/den := by
      dsimp only [a,b]
      rw [Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith only [hsum]
    have hi₀ : (i:ℝ)/1000 ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one (by norm_num)).2 (by exact_mod_cast hi)⟩
    have hi₁ : ((i+1:ℕ):ℝ)/1000 ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one (by norm_num)).2 (by exact_mod_cast hi')⟩
    have hC := (gain_concave r ((cap:ℝ)/r)).2 hi₀ hi₁ ha hb hab
    simp only [smul_eq_mul] at hC
    rw [show a*((i:ℝ)/1000)+b*(((i+1:ℕ):ℝ)/1000)=(num:ℝ)/den by
      simpa only [mul_div_assoc] using hmix] at hC
    have ht : (↑((gainNode r cap i*(den-j)+gainNode r cap (i+1)*j)/den):ℝ)/gainScale ≤
        a*((gainNode r cap i:ℝ)/gainScale)+b*((gainNode r cap (i+1):ℝ)/gainScale) := by
      refine (div_le_div_of_nonneg_right (QuadCheck.floor_nat hd).1 hscale.le).trans_eq ?_
      dsimp only [a,b]
      push_cast
      ring
    exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left (gainNode_lower hr hi) ha)
      (mul_le_mul_of_nonneg_left (gainNode_lower hr hi') hb)).trans hC)

end ScreenGrid
end V8.RealModel
