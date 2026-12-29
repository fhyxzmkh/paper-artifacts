import Rounds
import Gram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Polar
open Finset Filter Real Topology
noncomputable section

variable {I : Type*} [Fintype I] {A : Type*} [CommRing A]

def mass (E : A →+ ℝ) (T : I → I → A) :=
  ∑ i, ∑ a, E (T i a * T i a)

theorem row_mass_bound (E : A →+ ℝ) (T : I → I → A) :
    mass E T ^ 2 ≤ (Fintype.card I : ℝ) * leftGramSq E T := by
  classical
  let f := fun i j => ∑ a, E (T i a * T j a)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => f i i)
  simp only [one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  exact single_le_sum (f := fun j => (f i j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

variable (E : A →+ ℝ) (V : A → Prop)
  (addV : ∀ x y, V x → V y → V (x+y))
  (subV : ∀ x y, V x → V y → V (x-y))
  (four : ∀ x, V x → E (x^4) = 3 * E (x^2)^2)

include addV subV four in
theorem normalized_gram (T : I → I → A) (ht : ∀ i a, V (T i a))
    {p z : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    (cov : covEnergy E T ≤ p*z) :
    (mass E T / p)^2 ≤ gramVar E T / p + z := by
  have h := row_mass_bound E T
  rw [dim] at h
  have hh := gram_lower E V addV subV four T ht
  rw [div_pow,div_le_iff₀ (by positivity)]
  have h1 : (gramVar E T / p + z) * p^2 = p * (gramVar E T + p*z) := by
    field_simp
  rw [h1]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [cov,hh]) hp.le)

include addV subV four in
theorem gaussian_obstruction (T : I → I → A) (ht : ∀ i a, V (T i a))
    {p z m d D c₁ c₃ : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    (cov : covEnergy E T ≤ p*z) (hd : 0 ≤ d) (hz : 0 ≤ z) (hm : m ≤ 1)
    (hD0 : 0 ≤ D) (hD : D ≤ d*(d+2)) (trim : m-4*D ≤ mass E T / p)
    (l1 : c₁ ≤ 6*D) (l3 : c₃ ≤ 120) (h3 : 0 ≤ c₃)
    (cs : (gramVar E T / p)^2 ≤ c₁*c₃) :
    m ≤ (25/4) * quarter d + √z :=
  gaussian_step hd hz hm hD0 hD trim l1 l3 h3 cs
    (normalized_gram E V addV subV four T ht hp dim cov)

/-- Combine the per-batch estimate, the finite recurrence and Procrustes.
The estimates here are *after* conditional averaging and Jensen. -/
theorem posterior_bound (d inc : ℕ → ℝ) (B : ℕ) (z v C : ℝ)
    (start : d 0 = 1) (pos : ∀ j, 0 ≤ d j)
    (obstruction : ∀ j, j < B → inc j ≤ (25/4) * quarter (d (j+1)) + √z)
    (lip : ∀ j, j < B → d j ≤ d (j+1) + √(inc j))
    (budget : v ≤ 1) (proc : 2*C = 1 + v - d B ^ 2) :
    C ≤ 1 - (barrier B (quarter z))^2 / 2 := by
  apply finite_capture (fun i => min 1 (d i)) B _ v C _ _ _ budget
  · have h := min_le_right (1:ℝ) (d B)
    have a := le_min (show (0:ℝ) ≤ 1 by norm_num) (pos B)
    nlinarith only [proc,h,a]
  · simp [start]
  · intro i; exact le_min (by norm_num) (pos i)
  · intro i hi
    exact backward_step (pos _) (obstruction i hi) (lip i hi)

/-- A dimension-indexed witness. Values are normalized captures. The
comparison to a near-optimal policy and the analytic estimates are inputs. -/
structure Witness (n : ℕ) (z value : ℝ) where
  d : ℕ → ℝ
  inc : ℕ → ℝ
  energy : ℝ
  start : d 0 = 1
  pos : ∀ j, 0 ≤ d j
  obstruction : ∀ j, j < n → inc j ≤ (25/4)*quarter (d (j+1)) + √z
  lip : ∀ j, j < n → d j ≤ d (j+1) + √(inc j)
  budget : energy ≤ 1
  proc : 2*value = 1 + energy - d n ^ 2

theorem dimension_gap {n : ℕ} {C : ℝ} (z cap slack : ℕ → ℝ)
    (hz : Tendsto z atTop (𝓝 0)) (hs : Tendsto slack atTop (𝓝 0))
    (h : ∀ᶠ p in atTop, C ≤ cap p + slack p ∧ Nonempty (Witness n (z p) (cap p))) :
    C ≤ 1 - (barrier n 0)^2/2 := by
  have he : Tendsto (fun p => quarter (z p)) atTop (𝓝 0) := by
    simpa [quarter] using hz.sqrt.sqrt
  have hl := (barrier_limit n he).add hs
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [h] with p hp
  obtain ⟨hcap,⟨w⟩⟩ := hp
  exact hcap.trans (add_le_add_left (posterior_bound w.d w.inc n _ _ _ w.start w.pos
    w.obstruction w.lip w.budget w.proc) _)

/-- End-to-end scalar implication using finite-dimensional witnesses for any
batch cap, rather than assuming a limiting strict gap. The existence of the
witnesses, the energy ceiling and the achievable lower bound are explicit
analytic inputs. No passage between simultaneous limits is assumed. -/
theorem batch_characterization {ι : Type*} {l : Filter ι}
    (u : ι → ℝ) (B : ι → ℕ) (C : ι → ℝ)
    (small : Tendsto u l (𝓝 0))
    (upper : ∀ i, C i ≤ 1)
    (finite : ∀ n i, B i ≤ n → ∃ z cap slack : ℕ → ℝ,
      Tendsto z atTop (𝓝 0) ∧ Tendsto slack atTop (𝓝 0) ∧
      ∀ᶠ p in atTop, C i ≤ cap p + slack p ∧ Nonempty (Witness n (z p) (cap p)))
    (construct : ∀ i, 4 ≤ B i →
      (1 - 2*u i - exp (-(√(B i : ℝ)/2))) / √(1 + (√(B i : ℝ))⁻¹) ≤ C i) :
    Tendsto C l (𝓝 1) ↔ Tendsto B l atTop := by
  apply batch_iff u B C small upper _ construct
  intro n i hi
  obtain ⟨z,cap,slack,hz,hs,h⟩ := finite n i hi
  exact dimension_gap z cap slack hz hs h

end
end Polar

#print axioms Polar.row_mass_bound
#print axioms Polar.normalized_gram
#print axioms Polar.gaussian_obstruction
#print axioms Polar.posterior_bound
#print axioms Polar.dimension_gap
#print axioms Polar.batch_characterization
