import BitProbability
import BitRank
import BitCount

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Certificate
variable {I L Ω K : Type} [Fintype I] [LinearOrder L] [Fintype L] [MeasurableSpace Ω]
variable {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)]

abbrev Pairs (L : Type) [LinearOrder L] := {ij : L × L // ij.1 < ij.2}

def differences (P : L → Vec I) (j : Pairs L) := P j.val.1 - P j.val.2

/-- Number of reports to reassign from surplus coordinates. -/
def changes (x u : Hist I) := ∑ i, (x i - u i).toNat

theorem changes_mass {n : ℕ} {x u : Hist I} (hx : Legal n x) (hu : Legal n u) :
    mass (emp n u - emp n x) = (n:ℝ)⁻¹ * (2 * (changes x u:ℝ)) := by
  have hi : ∑ i, |u i - x i| = 2 * (changes x u:ℤ) := by
    calc
      _ = ∑ i, (2 * ((x i - u i).toNat:ℤ) + (u i - x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_eq_max_neg]
        omega
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hu.1,hx.1,← Finset.mul_sum]
        simp [changes]
  have hr : ∑ i, |(u i:ℝ) - (x i:ℝ)| = 2 * (changes x u:ℝ) := by exact_mod_cast hi
  rw [← hr,← emp_sub,emp,mass_scale,abs_of_nonneg (by positivity)]
  simp [mass,liftZ]


theorem in_budget {n : ℕ} (hn : 0 < n) {x u : Hist I} (hx : Legal n x) (hu : Legal n u)
    {e : ℝ} (h : mass (emp n u - emp n x) ≤ e) :
    changes x u ≤ ⌊(n:ℝ) * (e / 2)⌋₊ := by
  rw [changes_mass hx hu,inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)] at h
  apply Nat.le_floor
  linarith


variable {μ : L → Measure Ω} {P : L → Vec I}
def errorSet (X : ∀ i, Source (μ i) (P i)) (M : K → I → ℚ) (S : ∀ n, Hist I →+ Γ n)
    (ψ : ∀ n, Vec K → Γ n → L) (ε : ℝ) (i : L) (n : ℕ) : Set Ω :=
  {ω | ∃ u, Legal n u ∧ changes (counts (X i) n ω) u ≤ ⌊(n:ℝ) * ε⌋₊ ∧
      ψ n (free M u) (S n u) ≠ i}

def FullRadius (X : ∀ i, Source (μ i) (P i)) (M : K → I → ℚ) (S : ∀ n, Hist I →+ Γ n)
    (Δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < Δ / 2 →
    ∃ ψ : ∀ n, Vec K → Γ n → L, ∀ i,
      Tendsto (fun n => μ i (errorSet X M S ψ ε i n)) atTop (𝓝 0)

omit [Fintype L] in
theorem full_pair {X : ∀ i, Source (μ i) (P i)} {M : K → I → ℚ} {S : ∀ n, Hist I →+ Γ n}
    {Δ : ℝ} (h : FullRadius X M S Δ) (j : Pairs L) (hd : mass (differences P j) = 2 * Δ) :
    FullPair (X j.val.1) (X j.val.2) (free M) S := by
  intro e he hlt
  unfold differences at hd
  obtain ⟨ψ,hψ⟩ := h (e/2) (by linarith) (by linarith)
  let test := fun n a s => decide (ψ n a s = j.val.1)
  have ha (i : L) (t : Bool) (hi : decide (i = j.val.1) = t) :
      Tendsto (fun n => μ i (Failure (X i) (free M) S test t e n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hψ i)
    · exact Eventually.of_forall fun _ => bot_le
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply measure_mono
    rintro ω ⟨u,hu,hc,hwrong⟩
    refine ⟨u,hu,in_budget hn (counts_legal (X i) n ω) hu hc,?_⟩
    intro heq
    apply hwrong
    simp only [test,heq,hi]
  exact ⟨test,ha _ true (by simp),ha _ false (by simp [ne_of_gt j.property])⟩


/-- The converse for arbitrary sample-size-dependent abelian aggregates.
The free table and hypotheses stay fixed as n tends to infinity. -/
theorem bit_lower_bound [Nonempty I] [Nontrivial L] [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Source (μ i) (P i)} {M : K → I → ℚ} {S : ∀ n, Hist I →+ Γ n}
    {Δ : ℝ} (hΔ : 0 < Δ) (hp : ∀ i, Law (P i))
    (hd : ∀ j : Pairs L, mass (differences P j) = 2 * Δ)
    (ht : ∃ k, ∀ i, M k i = 1) (h : FullRadius X M S Δ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (rankCost M (differences P) : ℝ) * Real.logb 2 n - C ≤ (bits (free M) S n : ℝ) := by
  obtain ⟨i,k,hik⟩ := exists_pair_lt L
  let _ : Nonempty (Pairs L) := ⟨⟨(i,k),hik⟩⟩
  have hpos : ∀ j, 0 < mass (differences P j) := fun j => by rw [hd j]; positivity
  apply from_state_to_bits
  exact state_bound (P := fun j : Pairs L => P j.val.1) (Q := fun j => P j.val.2)
    (fun j => hp _) (fun j => hp _) hpos (fun j => safe_of_full (full_pair h j (hd j)))
    (rank_bridge M ht (differences P)) (fits_bits _ _)

#print axioms bit_lower_bound
#print axioms rank_attained

end Certificate