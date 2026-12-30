import IntegerBaseline
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16000
namespace Preprint.Lattice

def term (m a r : ℕ) : ℕ := (2*r+1)^m * a^r
def partialNum (m a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => b * partialNum m a b r + term m a (r+1)

def Cert (T n a b N u : ℕ) : Prop :=
  5 * (2*N+3)^(T+2) * (a+1) ≤ 4 * (2*N+1)^(T+2) * b ∧
  10^6 * (partialNum (T+2) (a+1) b N + 4 * term (T+2) (a+1) N) ≤
    (10^6 + 48*n*u) * partialNum T a b N

instance (T n a b N u : ℕ) : Decidable (Cert T n a b N u) := by
  unfold Cert
  infer_instance

noncomputable section
def level (m : ℕ) (q : ℝ) (r : ℕ) : ℝ := width r ^ m * q^r

theorem scale (m a b r : ℕ) (hb : 0 < b) :
    (b:ℝ)^r * level m ((a:ℝ)/b) r = term m a r := by
  unfold level width term
  push_cast
  rw [div_pow]
  have hb' : (b:ℝ) ≠ 0 := by positivity
  field_simp

theorem scalePartial (m a b N : ℕ) (hb : 0 < b) :
    (b:ℝ)^N * ∑ r ∈ Finset.range (N+1), level m ((a:ℝ)/b) r = partialNum m a b N := by
  induction N with
  | zero => simp [level, width, partialNum]
  | succ N ih =>
    rw [Finset.sum_range_succ,mul_add,scale _ _ _ _ hb,partialNum]
    push_cast
    rw [← ih, pow_succ]
    ring

theorem tailRatio (m a b N : ℕ) (hb : 0 < b)
    (h : 5*(2*N+3)^m*a ≤ 4*(2*N+1)^m*b) (r : ℕ) (hr : N ≤ r) :
    level m ((a:ℝ)/b) (r+1) ≤ level m ((a:ℝ)/b) r * (4/5) := by
  have h' : 5*((2:ℝ)*N+3)^m*a ≤ 4*((2:ℝ)*N+1)^m*b := by exact_mod_cast h
  have ht : width (r+1)^m * ((2:ℝ)*N+1)^m ≤ width r ^ m * ((2:ℝ)*N+3)^m := by
    rw [← mul_pow,← mul_pow]
    unfold width
    push_cast
    have hr' : (N:ℝ) ≤ r := by exact_mod_cast hr
    gcongr ?_ ^ m
    nlinarith
  have hc : width (r+1)^m * ((a:ℝ)/b) ≤ width r ^ m * (4/5) := by
    have hb' : (0:ℝ) < b := by positivity
    apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)*N+1)^m by positivity)
    rw [mul_right_comm, mul_right_comm (width r ^ m)]
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hb' (by norm_num)]
    have hw : 0 ≤ width r ^ m := by unfold width; positivity
    nlinarith only [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 5*a by positivity),
      mul_le_mul_of_nonneg_left h' hw]
  unfold level
  rw [pow_succ]
  convert mul_le_mul_of_nonneg_right hc (show 0 ≤ ((a:ℝ)/b)^r by positivity) using 1 <;> ring

theorem upperTail (m a b N : ℕ) (hb : 0 < b)
    (h : 5*(2*N+3)^m*a ≤ 4*(2*N+1)^m*b) {q : ℝ} (hq : 0 < q) (hl : q < 1)
    (hu : q ≤ (a:ℝ)/b) :
    (b:ℝ)^N * A m q ≤ (partialNum m a b N:ℝ) + 4 * term m a N := by
  let p := (a:ℝ)/b
  have step (k : ℕ) : level m p (k+N) ≤ (4/5:ℝ)^k * level m p N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k+1+N=k+N+1 by omega,pow_succ,mul_right_comm]
      exact le_trans (tailRatio m a b N hb h (k+N) (by omega))
        (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hu' (r : ℕ) : level m q r ≤ level m p r := by
    unfold level width p
    gcongr
  have ht := (hasSum_nat_add_iff' N (f:=level m q)).mpr (series m hq hl)
  have hs := hasSum_le (fun k => (hu' _).trans (step k)) ht
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).mul_right (level m p N))
  norm_num at hs
  have hp := Finset.sum_le_sum (s:=Finset.range N) (fun i _ => hu' i)
  rw [← scalePartial _ _ _ _ hb, ← scale _ _ _ _ hb, Finset.sum_range_succ]
  change _ ≤ _ * (_ + level m p N) + _ * (_ * level m p N)
  have hx : A m q ≤ (∑ i ∈ Finset.range N, level m p i) + level m p N + 4 * level m p N := by
    linarith
  convert mul_le_mul_of_nonneg_left hx (show 0 ≤ (b:ℝ)^N by positivity) using 1
  ring

theorem certified {T n a b N u : ℕ} (hn : 0 < n) (hb : 0 < b)
    {q : ℝ} (hq : 0 < q) (hl : q < 1)
    (h : (a:ℝ)/b ≤ q ∧ q ≤ ((a+1:ℕ):ℝ)/b) (c : Cert T n a b N u) :
    (A (T+2) q / A T q - 1) / (48*n) ≤ u / (10:ℝ)^6 := by
  have hu := upperTail (T+2) (a+1) b N hb c.1 hq hl h.2
  have hd : (partialNum T a b N : ℝ) ≤ (b:ℝ)^N * A T q := by
    rw [← scalePartial _ _ _ _ hb]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ ((series T hq hl).summable.sum_le_tsum (Finset.range (N+1))
      (fun r _ => by unfold width; positivity))
    apply Finset.sum_le_sum
    intro r _
    unfold level width
    have := h.1
    gcongr
  have he : (10:ℝ)^6 * ((partialNum (T+2) (a+1) b N:ℝ) + 4 * term (T+2) (a+1) N) ≤
      ((10:ℝ)^6 + 48*n*u) * partialNum T a b N := by exact_mod_cast c.2
  have e := (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 10^6 by norm_num)).trans
    (he.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
  have hp := Apos T hq hl
  have hn' : (0:ℝ) < n := by positivity
  have hh : (10:ℝ)^6 * A (T+2) q ≤ ((10:ℝ)^6 + 48*n*u) * A T q := by
    apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ)^N by positivity)
    linarith only [e]
  field_simp
  linarith only [hh]

end
end Preprint.Lattice
