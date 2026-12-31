import V8Math.OrderBinomial
import Mathlib.Tactic.LinearCombination

open Set
set_option autoImplicit false
set_option maxRecDepth 4000
namespace V8.RealModel
namespace ScreenGrid

def precision : ℕ := 10^114

structure IntRange where
  lower : ℕ
  upper : ℕ
  deriving DecidableEq

def IntRange.Holds (a : IntRange) (x : ℝ) : Prop :=
  (a.lower:ℝ) ≤ x*precision ∧ x*precision ≤ (a.upper:ℝ)

private theorem precision_pos : (0:ℝ) < precision := by exact_mod_cast (show 0 < precision by decide)

def ceilQuotient (x d : ℕ) : ℕ := (x+d-1)/d

private theorem div_scaled_le {a b : ℕ} (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem le_ceilQuotient {a b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ (ceilQuotient a b:ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  have h := (Nat.div_lt_iff_lt_mul hb).mp
    (Nat.lt_succ_self ((a+b-1)/b))
  change a+b-1 < ((a+b-1)/b+1)*b at h
  rw [Nat.add_mul, Nat.one_mul] at h
  exact_mod_cast (show a ≤ (a+b-1)/b*b by omega)

def IntRange.ratio (a : IntRange) (num den : ℕ) : IntRange :=
  ⟨a.lower*num/den,ceilQuotient (a.upper*num) den⟩

theorem IntRange.Holds.ratio {a : IntRange} {x : ℝ} {num den : ℕ}
    (ha : a.Holds x) (hden : 0 < den) : (a.ratio num den).Holds (x*(num:ℝ)/den) := by
  unfold IntRange.Holds IntRange.ratio
  have hd : 0 < (den:ℝ) := by exact_mod_cast hden
  constructor
  · refine (div_scaled_le hden).trans ((div_le_iff₀ hd).2 ?_)
    rw [Nat.cast_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hd.ne']
    calc
      (a.lower:ℝ)*num ≤ (x*precision)*num := mul_le_mul_of_nonneg_right ha.1 (by positivity)
      _ = x*num*precision := by ring
  · refine ((le_div_iff₀ hd).2 ?_).trans (le_ceilQuotient hden)
    rw [Nat.cast_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hd.ne']
    calc
      x*num*precision = (x*precision)*num := by ring
      _ ≤ (a.upper:ℝ)*num := mul_le_mul_of_nonneg_right ha.2 (by positivity)

def IntRange.square (a : IntRange) : IntRange :=
  ⟨a.lower^2/precision,ceilQuotient (a.upper^2) precision⟩

theorem IntRange.Holds.square {a : IntRange} {x : ℝ} (ha : a.Holds x) :
    a.square.Holds (x^2) := by
  have hs : 0 < precision := by decide
  have hx : 0 ≤ x*precision := (Nat.cast_nonneg _).trans ha.1
  constructor
  · apply (div_scaled_le hs).trans
    rw [div_le_iff₀ precision_pos, Nat.cast_pow, ← show (x*(precision:ℝ))^2=x^2*precision*precision by ring]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha.1 _
  · apply _root_.le_trans _ (le_ceilQuotient hs)
    rw [le_div_iff₀ precision_pos, Nat.cast_pow, ← show (x*(precision:ℝ))^2=x^2*precision*precision by ring]
    exact pow_le_pow_left₀ hx ha.2 _

def powerRange (num den n : ℕ) : IntRange :=
  if h : n = 0 then ⟨precision,precision⟩ else
    let a := (powerRange num den (n/2)).square
    if n%2 = 0 then a else a.ratio num den
termination_by n
decreasing_by omega

theorem powerRange_sound {num den : ℕ} (hden : 0 < den) (n : ℕ) :
    (powerRange num den n).Holds (((num:ℝ)/den)^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [powerRange]
    split_ifs with hz he
    · subst n
      simp [IntRange.Holds]
    · have heq : n = n/2*2 := by omega
      simpa only [← pow_mul, ← heq] using (ih (n/2) (by omega)).square
    · have heq : n/2*2+1 = n := by omega
      have h := (ih (n/2) (by omega)).square.ratio (num:=num) hden
      rw [mul_div_assoc, ← pow_mul, ← pow_succ, heq] at h
      exact h

theorem binWeight_successor {n j : ℕ} (hj : j < n) {p : ℝ} (hp : p < 1) :
    Ranks.binWeight n (j+1) p =
      Ranks.binWeight n j p * ((n-j:ℕ):ℝ)*p/((j+1:ℕ)*(1-p)) := by
  have hchoose : (n.choose (j+1):ℝ)*(j+1) = (n.choose j:ℝ)*((n-j:ℕ):ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq n j)
  have hh : (n-j) = n-(j+1)+1 := by omega
  rw [Ranks.binWeight, Ranks.binWeight, hh, pow_succ (1-p), pow_succ p]
  push_cast at *
  have hshift : (↑(n-(j+1)):ℝ)+1 = ((n-j:ℕ):ℝ) := by exact_mod_cast hh.symm
  rw [hshift]
  apply (eq_div_iff (mul_ne_zero (by positivity) (sub_ne_zero.mpr hp.ne.symm))).2
  linear_combination (p^j*p*(1-p)^(n-(j+1))*(1-p))*hchoose

def massRange (n num den : ℕ) : ℕ → IntRange
  | 0 => powerRange (den-num) den n
  | j+1 => (massRange n num den j).ratio ((n-j)*num) ((j+1)*(den-num))

theorem massRange_sound {n num den : ℕ} (hp : num < den) {j : ℕ} (hj : j ≤ n) :
    (massRange n num den j).Holds (Ranks.binWeight n j ((num:ℝ)/den)) := by
  have hd : 0 < den := (Nat.zero_le num).trans_lt hp
  have hdr : 0 < (den:ℝ) := by exact_mod_cast hd
  have hpost : (num:ℝ) < den := by exact_mod_cast hp
  have hdiff : 0 < den-num := Nat.sub_pos_of_lt hp
  have hp1 : (num:ℝ)/den < 1 := (div_lt_one hdr).2 hpost
  have he : ((den-num:ℕ):ℝ)/den = 1-(num:ℝ)/den := by
    rw [Nat.cast_sub hp.le, sub_div, div_self hdr.ne']
  induction j with
  | zero =>
    simpa [massRange, Ranks.binWeight, he] using powerRange_sound (num:=den-num) hd n
  | succ j ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    have hfactor : 0 < (j+1)*(den-num) := Nat.mul_pos (by omega) hdiff
    have ha := (ih hj'.le).ratio (num:=(n-j)*num) hfactor
    rw [massRange, binWeight_successor hj' hp1]
    convert ha using 1
    push_cast
    rw [Nat.cast_sub hp.le]
    field_simp

end ScreenGrid
end V8.RealModel
