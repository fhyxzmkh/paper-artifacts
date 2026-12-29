import MatrixReward
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Matrix MeasureTheory Real Finset Filter Topology
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Sq" => (J → J → ℝ)

lemma energy_pos (x : Sq) : 0 ≤ energySq x :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (dim_pos n).le

lemma nuc_bounds (x : Sq) : 0 ≤ nucMean x ∧ nucMean x ≤ √(energySq x) := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => sqrt_nonneg _) (dim_pos n).le, le_sqrt_of_sq_le ?_⟩
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ)) (sv (Matrix.of x))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,Nat.cast_succ,nsmul_eq_mul,
    mul_one,sv_energy,Matrix.of_apply] at h
  have hp := dim_pos n
  rw [nucMean,energySq,div_pow,div_le_div_iff₀ (by positivity) hp]
  exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by unfold dim; ring)

lemma gain_abs (q : Policy (Ambient n)) (k : ℕ) {W : Answers k → Ambient n}
    (bw : ∀ h, ‖W h‖ ≤ √(dim n)) (x : Sq) :
    |gain q k W x| / dim n ≤ √(energySq x) := by
  have hp := dim_pos n
  apply (div_le_div_of_nonneg_right (decision_bound (vec x)
    (W ((play q k).hist (white n x))) (bw _)) hp.le).trans
  apply le_sqrt_of_sq_le
  rw [div_pow,mul_pow,sq_sqrt hp.le,vec_norm_sq,energySq]
  field_simp
  exact le_rfl

structure Strategy (n k : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  query : Ω → Policy (Ambient n)
  choice : Ω → Answers k → Ambient n
  measurable : ∀ w, Measurable (choice w)
  bound : ∀ w h, ‖choice w h‖ ≤ √(dim n)
  joint : Measurable (fun z : Ω × (Fin (n+1) → Fin (n+1) → ℝ) =>
    gain (query z.1) k (choice z.1) z.2)

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
def payoff (P : Strategy n k Ω) (w : Ω) (x : Sq) :=
  gain (P.query w) k (P.choice w) x / dim n

def avg (P : Strategy n k Ω) (x : Sq) := ∫ w, payoff P w x ∂ν

lemma payoff_bound (P : Strategy n k Ω) (w : Ω) (x : Sq) :
    ‖payoff P w x‖ ≤ √(energySq x) := by
  rw [payoff,norm_div,Real.norm_of_nonneg (dim_pos n).le]
  exact gain_abs _ _ (P.bound w) x

lemma avg_bound (P : Strategy n k Ω) (x : Sq) :
    |avg ν P x| ≤ √(energySq x) := by
  simpa [Real.norm_eq_abs,avg] using norm_integral_le_of_norm_le_const (μ:=ν)
    (f:=fun w => payoff P w x) (ae_of_all _ (fun w => payoff_bound P w x))

lemma sqrt_energy_int (n : ℕ) :
    Integrable (fun x => √(energySq x)) (ensemble n) := by
  apply ((integrable_const (1:ℝ)).add (energy_int n)).mono'
  · exact (energy_int n).aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  · filter_upwards with x
    change ‖√(energySq x)‖ ≤ 1 + energySq x
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    nlinarith [sq_sqrt (energy_pos x),sq_nonneg (√(energySq x)-1)]

theorem avg_ceiling (P : Strategy n k Ω) :
    Integrable (avg ν P) (ensemble n) ∧
    (∫ x, avg ν P x ∂ensemble n) ≤ √(k:ℝ)/dim n := by
  have hj : Integrable (Function.uncurry (payoff P)) (ν.prod (ensemble n)) :=
    ((sqrt_energy_int n).comp_snd (μ:=ν)).mono' (P.joint.div_const _).aestronglyMeasurable
      (ae_of_all _ fun z => payoff_bound P z.1 z.2)
  refine ⟨hj.integral_prod_right,?_⟩
  unfold avg
  rw [← integral_integral_swap (f:=payoff P) hj]
  have h (w : Ω) : (∫ x, payoff P w x ∂ensemble n) ≤ √(k:ℝ)/dim n := by
    unfold payoff
    rw [integral_div]
    exact div_le_div_of_nonneg_right (matrix_reward (P.query w) k (P.measurable w) (P.bound w)).2 (dim_pos n).le
  simpa using integral_mono hj.integral_prod_left (integrable_const (√(k:ℝ)/dim n)) h

/-- A measurable majorant for failure of the class constraint. This also
allows nonmeasurable classes with measurable inner approximations. -/
def Exceptional (S : Set Sq) (δ : ℝ) : Prop :=
  ∃ b : Sq → ℝ, Integrable b (ensemble n) ∧
    (∀ x, 0 ≤ b x) ∧ (∀ x, x ∉ S → 1 ≤ b x) ∧ (∫ x, b x ∂ensemble n) ≤ δ

theorem typical_bound (P : Strategy n k Ω) (S : Set Sq) {c η : ℝ}
    (hc : c ∈ Set.Icc (0:ℝ) 1) (he : 0 < η) (hs : Exceptional S (η^2))
    (wins : ∀ x ∈ S, c * nucMean x ≤ avg ν P x) :
    c * (∫ x, nucMean x ∂ensemble n) ≤ √(k:ℝ)/dim n + 2*η := by
  obtain ⟨b,ib,hb,fail,small⟩ := hs
  obtain ⟨ia,ua⟩ := avg_ceiling ν P
  have h (x) : c*nucMean x ≤ avg ν P x + (η * energySq x + b x / η) := by
    by_cases hx : x ∈ S
    · exact (wins x hx).trans (le_add_of_nonneg_right
        (add_nonneg (mul_nonneg he.le (energy_pos _)) (div_nonneg (hb _) he.le)))
    have hn := (mul_le_of_le_one_left (nuc_bounds x).1 hc.2).trans (nuc_bounds x).2
    have ha := (abs_le.mp (avg_bound ν P x)).1
    have e : 2 * √(energySq x) ≤ η * energySq x + b x / η := by
      rw [← sub_le_iff_le_add',le_div_iff₀ he]
      nlinarith only [fail x hx,sq_nonneg (η*√(energySq x)-1),
        congrArg (fun y => η^2*y) (sq_sqrt (energy_pos x))]
    linarith
  have h1 := (energy_int n).const_mul η
  have h2 := ib.div_const η
  have h3 := integral_mono ((nuc_integrable n).const_mul c) (ia.add (h1.add h2)) h
  simp only [Pi.add_apply] at h3
  have h12 : Integrable (fun x => η*energySq x + b x/η) (ensemble n) := h1.add h2
  rw [integral_const_mul,integral_add ia h12,integral_add h1 h2,
    integral_const_mul,energy_one,integral_div] at h3
  have hb' : (∫ x, b x ∂ensemble n) / η ≤ η := (div_le_iff₀ he).mpr (by simpa [sq] using small)
  linarith only [h3,hb',ua]

def retention (S : Set Sq) (k : ℕ) : Set ℝ :=
  insert 0 {c | c ∈ Set.Icc (0:ℝ) 1 ∧ ∃ P : Strategy n k Ω,
    ∀ x ∈ S, c * nucMean x ≤ avg ν P x}

def risk (S : Set Sq) (k : ℕ) := 1 - sSup (retention ν S k)

theorem finite_minimax (S : Set Sq) (k : ℕ) {η : ℝ}
    (he : 0 < η) (hs : Exceptional S (η^2)) :
    (1-risk ν S k) * (∫ x, nucMean x ∂ensemble n) ≤ √(k:ℝ)/dim n + 2*η := by
  rw [risk,sub_sub_cancel]
  have hp := dim_pos n
  have h : 0 ≤ √(k:ℝ)/dim n + 2*η := by positivity
  have ne : (retention ν S k).Nonempty := ⟨0,Set.mem_insert _ _⟩
  have hn := integral_nonneg (μ:=ensemble n) (fun x => (nuc_bounds x).1)
  rcases hn.eq_or_lt with heq|hlt
  · rw [← heq,mul_zero];exact h
  apply (le_div_iff₀ hlt).mp
  apply csSup_le ne
  rintro c (rfl|⟨hc,P,hw⟩)
  · exact div_nonneg h hlt.le
  exact (le_div_iff₀ hlt).mpr (typical_bound ν P S hc he hs hw)

end
end Polar

#print axioms Polar.energy_pos
#print axioms Polar.nuc_bounds
#print axioms Polar.gain_abs
#print axioms Polar.payoff_bound
#print axioms Polar.avg_bound
#print axioms Polar.sqrt_energy_int
#print axioms Polar.avg_ceiling
#print axioms Polar.typical_bound
#print axioms Polar.finite_minimax
