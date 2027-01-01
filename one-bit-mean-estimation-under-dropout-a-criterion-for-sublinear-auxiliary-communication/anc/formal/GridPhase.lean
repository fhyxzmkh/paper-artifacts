import Midpoint
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1900000
variable {n : ℕ}

def phaseLaw : Measure ℝ := volume.restrict (Set.Ico (0:ℝ) 1)

theorem phase_probability : IsProbabilityMeasure phaseLaw := by
  constructor
  simp [phaseLaw,Real.volume_Ico]

def slotIndex (j : Fin n) := (j.val:ℤ)
def cutoff (n : ℕ) (x u : ℝ) := ⌈(n:ℝ)*x-u⌉ - 1

theorem cutoff_lt (x u : ℝ) (j : Fin n) :
    slotIndex j ≤ cutoff n x u ↔ u < (n:ℝ)*x-j.val := by
  rw [slotIndex,cutoff,show (j.val:ℤ) ≤ ⌈(n:ℝ)*x-u⌉-1 ↔ (j.val:ℤ) < ⌈(n:ℝ)*x-u⌉ by omega,
    Int.lt_ceil]
  push_cast
  constructor <;> intro h <;> linarith

theorem cutoff_bit (x u : ℝ) (j : Fin n) :
    slotIndex j ≤ cutoff n x u ↔ (j.val+u)/(n:ℝ) < x := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  rw [cutoff_lt,div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

def phaseBit (y u : ℝ) := if u < y then (1:ℝ) else 0

theorem phase_indicator (y : ℝ) :
    phaseBit y = Set.indicator (Set.Iio y) (fun _ => (1:ℝ)) := by
  funext u
  simp [phaseBit,Set.indicator]

theorem phase_integrable (y : ℝ) : Integrable (phaseBit y) phaseLaw := by
  let _ := phase_probability
  rw [phase_indicator]
  exact (integrable_const _).indicator measurableSet_Iio

theorem phase_mean (y : ℝ) :
    (∫ u, phaseBit y u ∂phaseLaw) = max y 0 - max (y-1) 0 := by
  have he : Set.Iio y ∩ Set.Ico (0:ℝ) 1 = Set.Ico 0 (min y 1) := by
    ext u
    simp [lt_min_iff,and_left_comm]
  rw [phase_indicator,integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,phaseLaw,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ico,
    sub_zero,ENNReal.toReal_ofReal']
  rcases le_total y 0 with h|h
  · rw [min_eq_left (by linarith),max_eq_right h,max_eq_right (by linarith),sub_zero]
  rcases le_total y 1 with h1|h1
  · rw [min_eq_left h1,max_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [min_eq_right h1,max_eq_left (by norm_num : (0:ℝ) ≤ 1),max_eq_left h,
      max_eq_left (by linarith)]
    ring

theorem slot_expansion (n : ℕ) (x u : ℝ) :
    slotCount (slotIndex (n:=n)) (cutoff n x u) =
      ∑ j ∈ range n, phaseBit (n*x-j) u := by
  unfold slotCount
  simp only [cutoff_lt]
  exact Fin.sum_univ_eq_sum_range (fun j => phaseBit (n*x-j) u) n

theorem slot_integrable (n : ℕ) (x : ℝ) :
    Integrable (fun u => slotCount (slotIndex (n:=n)) (cutoff n x u)) phaseLaw := by
  simp_rw [slot_expansion]
  exact integrable_finsetSum _ (fun _ _ => phase_integrable _)

theorem slot_mean (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∫ u, slotCount (slotIndex (n:=n)) (cutoff n x u) ∂phaseLaw) = n*x := by
  simp_rw [slot_expansion]
  rw [integral_finsetSum _ (fun _ _ => phase_integrable _)]
  let f := fun j : ℕ => max ((n:ℝ)*x-j) 0
  have h (i : ℕ) : (∫ u, phaseBit (n*x-i) u ∂phaseLaw) = f i - f (i+1) := by
    rw [phase_mean]
    simp [f,sub_sub]
  simp_rw [h]
  rw [sum_range_sub']
  have hp : 0 ≤ (n:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx.1
  have hu : (n:ℝ)*x ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2
  simp [f,max_eq_left hp,max_eq_right (sub_nonpos.mpr hu)]

def gridCuts (x : Fin n → ℝ) (u : ℝ) := fun i => cutoff n (x i) u

theorem grid_mid_integrable (S : Finset (Fin n)) (x : Fin n → ℝ) :
    Integrable (fun u => fixedMidpoint S slotIndex (gridCuts x u)) phaseLaw := by
  let _ := phase_probability
  have hc : Measurable (gridCuts x) := by
    apply Measurable.of_eval
    intro i
    unfold gridCuts cutoff
    fun_prop
  unfold fixedMidpoint
  apply Integrable.div_const
  apply integrable_finsetSum
  intro σ _
  apply integrable_finsetSum
  intro j _
  have hm : Measurable (fun u => slotWeight S slotIndex (gridCuts x u) σ j) :=
    (measurable_of_countable (f:=fun c => slotWeight S slotIndex c σ j)).comp hc
  apply (integrable_const (μ:=phaseLaw) (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs]
  unfold slotWeight
  split_ifs <;> norm_num

theorem grid_bias (S : Finset (Fin n)) (hS : S.Nonempty) (x : Fin n → ℝ)
    (hx : ∀ i ∈ S, x i ∈ Set.Icc (0:ℝ) 1) :
    |(∫ u, fixedMidpoint S slotIndex (gridCuts x u) ∂phaseLaw) -
      (∑ i ∈ S, x i)/S.card| ≤ (1-(S.card:ℝ)/n)/(2*S.card) := by
  let _ := phase_probability
  have hz : Function.Injective (slotIndex (n:=n)) := by
    intro i j h
    exact Fin.ext (Int.ofNat_inj.mp h)
  simpa only [Fintype.card_fin] using midpoint_bias_integral phaseLaw S hS slotIndex hz
    (gridCuts x) x (grid_mid_integrable S x) (fun i _ => slot_integrable n (x i))
    (fun i hi => by simpa only [Fintype.card_fin,gridCuts] using slot_mean n (x i) (hx i hi))


theorem endpoint_control {s n μ q0 q L K J H : ℝ} (hs : 0 < s) (hn : 0 < n)
    (hsn : s ≤ n) (rounding : |q0/n-μ| ≤ 1/n) (count : K-L = J)
    (deficit : s*|q-q0|/(2*n) - |K-L| ≤ H) :
    |s*(q/n-μ)| ≤ 1+2*(|J|+H) := by
  rw [count] at deficit
  have hd : s*|q/n-q0/n| ≤ 2*(|J|+H) := by
    rw [← sub_div,abs_div,abs_of_pos hn,← mul_div_assoc,div_le_iff₀ hn]
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)] at deficit
    linarith
  rw [abs_mul,abs_of_pos hs,show q/n-μ = (q/n-q0/n)+(q0/n-μ) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs.le).trans
  have hu := mul_le_mul_of_nonneg_left rounding hs.le
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hn] at hu
  have he : s*|q0/n-μ| ≤ 1 := by
    apply le_of_mul_le_mul_right _ hn
    linarith
  linarith

theorem midpoint_control {a b J H : ℝ}
    (ha : |a| ≤ 1+2*(|J|+H)) (hb : |b| ≤ 1+2*(|J|+H)) :
    ((a+b)/2)^2 ≤ 3+12*J^2+12*H^2 := by
  have h : |(a+b)/2| ≤ 1+2*(|J|+H) := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le a b]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  nlinarith [sq_abs J,sq_nonneg (1-2*|J|),sq_nonneg (1-2*H),sq_nonneg (2*|J|-2*H)]

theorem midpoint_risk {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (a b J H : Ω → ℝ) {s D C : ℝ}
    (hs : 0 < s) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hi : Measurable (fun x => (a x+b x)/2))
    (ha : ∀ x, |a x| ≤ 1+2*(|J x|+H x))
    (hb : ∀ x, |b x| ≤ 1+2*(|J x|+H x))
    (ij : Integrable (fun x => J x^2) ρ) (ih : Integrable (fun x => H x^2) ρ)
    (hj : (∫ x, J x^2 ∂ρ) ≤ 4+2*s*D) (hh : (∫ x, H x^2 ∂ρ) ≤ C) :
    (∫ x, ((a x+b x)/2)^2 ∂ρ)/s^2 ≤ (51+12*C)*(1/s^2+D/s) := by
  have hu : Integrable (fun x => 3+12*J x^2+12*H x^2) ρ :=
    ((integrable_const _).add (ij.const_mul _)).add (ih.const_mul _)
  have hl : Integrable (fun x => ((a x+b x)/2)^2) ρ := by
    apply hu.mono' (hi.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
    exact midpoint_control (ha x) (hb x)
  have hm := integral_mono hl hu (fun x => midpoint_control (ha x) (hb x))
  have hi0 : Integrable (fun x => 3+12*J x^2) ρ := (integrable_const _).add (ij.const_mul _)
  rw [integral_add hi0 (ih.const_mul _),
    integral_add (integrable_const _) (ij.const_mul _),
    integral_const_mul,integral_const_mul] at hm
  simp only [integral_const,probReal_univ,one_smul] at hm
  generalize (∫ x, ((a x+b x)/2)^2 ∂ρ) = r at hm ⊢
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hs.le hd) hc]

end Dropout

#print axioms Dropout.phase_probability
#print axioms Dropout.cutoff_lt
#print axioms Dropout.cutoff_bit
#print axioms Dropout.phase_indicator
#print axioms Dropout.phase_integrable
#print axioms Dropout.phase_mean
#print axioms Dropout.slot_expansion
#print axioms Dropout.slot_integrable
#print axioms Dropout.slot_mean
#print axioms Dropout.grid_mid_integrable
#print axioms Dropout.grid_bias
#print axioms Dropout.endpoint_control
#print axioms Dropout.midpoint_control
#print axioms Dropout.midpoint_risk
