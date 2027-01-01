import Scales
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Finset
set_option maxHeartbeats 1600000
noncomputable section
namespace Dropout
variable {Ω : Type*} [MeasurableSpace Ω]

/-- One reference coordinate. The first component carries all the other
    randomness, including the other columns, common coins, and levels. -/
def referenceLaw (μ : Measure Ω) (B : ℝ) :=
  μ.prod ((ENNReal.ofReal B⁻¹) • volume.restrict (Set.Ioc 0 B))

def moveCell (L B d : ℝ) (D : Ω → ℝ → ℝ) (x : Ω × ℝ) :=
  (B/L) * (Set.Ioc d (L+d)).indicator (fun v => D x.1 (v-d)) x.2

def ordinaryCell (μ : Measure Ω) (L d : ℝ) (e : Ω × ℝ → ℝ) (D : Ω → ℝ → ℝ) :=
  ∫ x, (∫ u in (0:ℝ)..L, e (x,u+d)*D x u)/L ∂μ

theorem transport_one (μ : Measure Ω) [SFinite μ] (L B d : ℝ)
    (hL : 0 < L) (hd : 0 ≤ d) (hb : L+d ≤ B)
    (e : Ω × ℝ → ℝ) (D : Ω → ℝ → ℝ)
    (hi : Integrable (fun x => e x * moveCell L B d D x) (referenceLaw μ B)) :
    ordinaryCell μ L d e D =
    ∫ x, e x * moveCell L B d D x ∂referenceLaw μ B := by
  have hB : 0 < B := by linarith
  unfold referenceLaw at *
  unfold ordinaryCell
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [translate_cell L B d hL hd hb (fun v => e (x,v)) (D x), integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ B⁻¹),smul_eq_mul,div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  simp only [moveCell,Set.indicator]
  split <;> ring

def widthWeight (L B : ℝ) (k : ℕ) (D : ℕ → Ω → ℝ → ℝ) (x : Ω × ℝ) :=
  (∑ i ∈ range k, moveCell L B i (D i) x)/(k:ℝ)

def widthCost (μ : Measure Ω) (L : ℝ) (k : ℕ) (e : Ω × ℝ → ℝ)
    (D : ℕ → Ω → ℝ → ℝ) :=
  (∑ i ∈ range k, ordinaryCell μ L i e (D i))/(k:ℝ)

theorem transport_width (μ : Measure Ω) [SFinite μ] (L B : ℝ) (k : ℕ)
    (hL : 0 < L) (hb : L+k ≤ B+1)
    (e : Ω × ℝ → ℝ) (D : ℕ → Ω → ℝ → ℝ)
    (hi : ∀ i ∈ range k, Integrable (fun x => e x * moveCell L B i (D i) x)
      (referenceLaw μ B)) :
    widthCost μ L k e D = ∫ x, e x * widthWeight L B k D x ∂referenceLaw μ B := by
  unfold widthCost widthWeight
  simp only [← mul_div_assoc,mul_sum]
  rw [integral_div,integral_finsetSum _ hi]
  congr 1
  apply sum_congr rfl
  intro i hi'
  have h : (i:ℝ)+1 ≤ k := by exact_mod_cast (mem_range.mp hi')
  exact transport_one μ L B i hL (by positivity) (by linarith) e (D i) (hi i hi')

omit [MeasurableSpace Ω] in
theorem width_bound (L B : ℝ) (k : ℕ) (hL : 0 < L) (hB : 0 < B) (hr : B ≤ 2*L)
    (D : ℕ → Ω → ℝ → ℝ) (hm : ∀ i ∈ range k, ∀ x u, |D i x u| ≤ 8*k)
    (x : Ω × ℝ) : |widthWeight L B k D x| ≤ 16*k := by
  by_cases hk : k=0
  · simp [hk,widthWeight]
  have h : 0 < (k:ℝ) := by positivity
  unfold widthWeight
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range k, 16*(k:ℝ) := by
      apply sum_le_sum
      intro i hi
      unfold moveCell
      rw [abs_mul,abs_of_pos (by positivity : 0 < B/L)]
      have h2 := (div_le_iff₀ hL).mpr hr
      simp only [Set.indicator]
      split
      · exact (mul_le_mul h2 (hm i hi _ _) (abs_nonneg _) (by norm_num)).trans (by linarith)
      · simp
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring


omit [MeasurableSpace Ω] in
theorem move_abs (L B d : ℝ) (hL : 0 < L) (hB : 0 < B) (D : Ω → ℝ → ℝ) (x : Ω × ℝ) :
    |moveCell L B d D x| = moveCell L B d (fun o t => |D o t|) x := by
  unfold moveCell
  rw [abs_mul,abs_of_pos (by positivity : 0 < B/L)]
  simp only [Set.indicator]
  split <;> simp

theorem width_integrable {ν : Measure (Ω × ℝ)} {L B : ℝ} {k : ℕ}
    {D : ℕ → Ω → ℝ → ℝ} (e : Ω × ℝ → ℝ)
    (hi : ∀ i ∈ range k, Integrable (fun x => e x * moveCell L B i (D i) x) ν) :
    Integrable (fun x => e x * widthWeight L B k D x) ν := by
  simp only [widthWeight,← mul_div_assoc,mul_sum]
  exact (integrable_finsetSum _ hi).div_const _

theorem width_l1 (μ : Measure Ω) [SFinite μ] (L B : ℝ) (k : ℕ)
    (hL : 0 < L) (hB : 0 < B) (hb : L+k ≤ B+1)
    (D : ℕ → Ω → ℝ → ℝ)
    (hi : ∀ i ∈ range k, Integrable (moveCell L B i (D i)) (referenceLaw μ B)) :
    (∫ x, |widthWeight L B k D x| ∂referenceLaw μ B) ≤
      widthCost μ L k (fun _ => 1) (fun i x u => |D i x u|) := by
  have hi' (i : ℕ) (h : i ∈ range k) :
      Integrable (fun x => (1:ℝ) * moveCell L B i (fun o t => |D i o t|) x)
        (referenceLaw μ B) := by
    simp only [one_mul,← move_abs L B _ hL hB (D i)]
    exact (hi i h).abs
  have hg : Integrable (widthWeight L B k D) (referenceLaw μ B) :=
    (integrable_finsetSum _ hi).div_const _
  rw [transport_width μ L B k hL hb _ _ hi']
  apply integral_mono hg.abs (width_integrable _ hi')
  intro x
  change |widthWeight L B k D x| ≤ 1 * _
  simp only [one_mul,widthWeight,abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => move_abs _ _ _ hL hB (D i) x)

structure MovingWindows (μ : Measure Ω) (B a Jtree V R : ℝ) (J : ℕ) where
  e : Ω × ℝ → ℝ
  k : ℕ → ℕ
  D : ℕ → ℕ → Ω → ℝ → ℝ
  q : ℕ → ℝ
  sizes : ∀ i, (k i:ℝ) = a*2^i
  base : 0 < B
  start : 0 < a
  support : ∀ i ∈ range J, 2*(k i:ℝ) ≤ B+1
  inactive : ∀ i, i ∉ range J → ∀ h x u, D i h x u = 0
  hmax : ∀ i, ∀ h ∈ range (k i), ∀ x u, |D i h x u| ≤ 8*k i
  hi : ∀ i ∈ range J, ∀ h ∈ range (k i),
    Integrable (moveCell (B+1-k i) B h (D i h)) (referenceLaw μ B)
  hx : ∀ i ∈ range J, ∀ h ∈ range (k i),
    Integrable (fun x => e x * moveCell (B+1-k i) B h (D i h) x) (referenceLaw μ B)
  hmass : ∀ i ∈ range J,
    widthCost μ (B+1-k i) (k i) (fun _ => 1) (fun h x u => |D i h x u|) ≤ 2*q i
  htree : ∑ i ∈ range J, a*2^i*q i ≤ Jtree*(J*V+a)
  hei : Integrable (fun x => (e x)^2) (referenceLaw μ B)
  he : (∫ x, (e x)^2 ∂referenceLaw μ B) ≤ 2*R
  hs : Integrable (fun x => (∑ i ∈ range J,
    widthWeight (B+1-k i) B (k i) (D i) x)^2) (referenceLaw μ B)

variable {μ : Measure Ω} {B a C V R : ℝ} {J : ℕ}

def heavyTerm (w : MovingWindows μ B a C V R J) :=
  (∑ i ∈ range J, widthCost μ (B+1-w.k i) (w.k i) w.e (w.D i))/(8*J)

theorem physical_shared [SFinite μ] (w : MovingWindows μ B a C V R J) (hj : 0 < J) :
    (8*J*heavyTerm w)^2 ≤ 2*R*(128*(C*(J*V+a))) := by
  let F := fun i => widthWeight (B+1-w.k i) B (w.k i) (w.D i)
  have hL (i : ℕ) (h : i ∈ range J) : 0 < B+1-w.k i := by
    linarith [w.support i h,w.base]
  have hi (i : ℕ) (h : i ∈ range J) : Integrable (F i) (referenceLaw μ B) :=
    (integrable_finsetSum _ (w.hi i h)).div_const _
  have hx (i : ℕ) (h : i ∈ range J) :
      Integrable (fun x => w.e x * F i x) (referenceLaw μ B) :=
    width_integrable w.e (w.hx i h)
  have hl (i : ℕ) (h : i ∈ range J) :
      (∫ x, |F i x| ∂referenceLaw μ B) ≤ 2*w.q i :=
    (width_l1 μ _ B _ (hL i h) w.base (by linarith) _ (w.hi i h)).trans (w.hmass i h)
  have hm (i : ℕ) (x : Ω × ℝ) : |F i x| ≤ 16*(a*2^i) := by
    rw [← w.sizes]
    by_cases h : i ∈ range J
    · exact width_bound _ _ _ (hL i h) w.base (by linarith [w.support i h]) _ (w.hmax i) x
    · have z (h' : ℕ) : moveCell (B+1-w.k i) B h' (w.D i h') x = 0 := by
        simp [moveCell,Set.indicator, w.inactive i h]
      simp [F,widthWeight,z]
  have heq : 8*J*heavyTerm w = ∫ x, w.e x * ∑ i ∈ range J, F i x ∂referenceLaw μ B := by
    unfold heavyTerm
    rw [mul_div_cancel₀ _ (by positivity : (8:ℝ)*J ≠ 0)]
    simp only [mul_sum]
    rw [integral_finsetSum _ hx]
    apply sum_congr rfl
    intro i h
    exact transport_width μ _ B _ (hL i h) (by linarith) w.e (w.D i) (w.hx i h)
  have hcross : Integrable (fun x => w.e x * ∑ i ∈ range J, F i x) (referenceLaw μ B) := by
    simp only [mul_sum]
    exact integrable_finsetSum _ hx
  rw [heq]
  apply error_general _ w.e (fun x => ∑ i ∈ range J, F i x) _ _ w.hei w.hs hcross w.he
  exact (energy_general _ F a w.start.le J w.q hi hm hl w.hs).trans
    (mul_le_mul_of_nonneg_left w.htree (by norm_num))

end Dropout

#print axioms Dropout.transport_one
#print axioms Dropout.transport_width
#print axioms Dropout.width_bound
#print axioms Dropout.move_abs
#print axioms Dropout.width_integrable
#print axioms Dropout.width_l1
#print axioms Dropout.physical_shared
