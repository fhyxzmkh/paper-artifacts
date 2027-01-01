import BitCore
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
Each report is an integer one-hot vector. We parameterize its distribution
by its mean, which is the probability vector for such a report. For each
hypothesis pair the two laws may live on the same measurable space with
different probability measures. Pairwise independence suffices here.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Certificate

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]

structure Source (μ : Measure Ω) (P : Vec I) where
  vote : ℕ → Ω → Hist I
  legal : ∀ n ω, Legal 1 (vote n ω)
  intg : Integrable (fun ω => liftZ I (vote 0 ω)) μ
  indep : Pairwise (fun i j =>
    IndepFun (fun ω => liftZ I (vote i ω)) (fun ω => liftZ I (vote j ω)) μ)
  same : ∀ i, IdentDistrib (fun ω => liftZ I (vote i ω)) (fun ω => liftZ I (vote 0 ω)) μ μ
  mean : (∫ ω, liftZ I (vote 0 ω) ∂μ) = P

variable {μ : Measure Ω} {P : Vec I}
def counts (X : Source μ P) (n : ℕ) (ω : Ω) : Hist I :=
  ∑ i ∈ Finset.range n, X.vote i ω

theorem counts_legal (X : Source μ P) (n : ℕ) (ω : Ω) : Legal n (counts X n ω) := by
  constructor
  · simp only [counts, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [fun i => (X.legal i ω).1]
  · intro i
    simp only [counts, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => (X.legal j ω).2 i

theorem concentration [IsProbabilityMeasure μ] (X : Source μ P) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => μ {ω | s ≤ mass (P - emp n (counts X n ω))}) atTop (𝓝 0) := by
  let f (n : ℕ) (ω : Ω) := liftZ I (X.vote n ω)
  let g (n : ℕ) (ω : Ω) := emp n (counts X n ω)
  have ae : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 P) := by
    have h := strong_law_ae f X.intg X.indep X.same
    have he : (∫ ω, f 0 ω ∂μ) = P := X.mean
    rw [he] at h
    simpa only [g,emp,counts,map_sum,f] using h
  have mg : ∀ n, AEStronglyMeasurable (g n) μ := by
    intro n
    have h := Finset.aestronglyMeasurable_fun_sum (f := f) (Finset.range n)
      (fun i _ => (X.same i).aestronglyMeasurable_fst)
    have hh := h.const_smul ((n:ℝ)⁻¹)
    simpa only [g, emp, counts, map_sum, f, Pi.smul_def] using hh
  let u (x : Vec I) := mass (P-x)
  have mc : Continuous u := mass_cont.comp (continuous_const.sub continuous_id)
  have hu : TendstoInMeasure μ (fun n ω => u (g n ω)) atTop (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => mc.comp_aestronglyMeasurable (mg n))
    filter_upwards [ae] with ω hω
    have h0 : u P = 0 := by simp [u,mass]
    simpa only [Function.comp_def,h0] using (mc.tendsto P).comp hω
  have hh := tendstoInMeasure_iff_norm.mp hu s hs
  simpa only [u,g,sub_zero,Real.norm_eq_abs,abs_of_nonneg (mass_nn _)] using hh

variable {A : Type} [AddCommGroup A] {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)]

/-- The decoder is tested on all reachable histograms. Both e and
the replacement budget below are expressed in l1 units, twice TV. -/
def Failure (X : Source μ P) (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n)
    (test : ∀ n, A → Γ n → Bool) (label : Bool) (e : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ u : Hist I, Legal n u ∧
    mass (emp n u - emp n (counts X n ω)) ≤ e ∧
    test n (F u) (S n u) ≠ label}

theorem center_correct [IsProbabilityMeasure μ] (X : Source μ P)
    {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n}
    {test : ∀ n, A → Γ n → Bool} {label : Bool} {e ε : ℝ} (hlt : e < ε)
    (hs : Tendsto (fun n => μ (Failure X F S test label ε n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ u, Legal n u → mass (emp n u - P) < e →
      test n (F u) (S n u) = label := by
  have h := (concentration X (sub_pos.mpr hlt)).add hs
  rw [zero_add] at h
  filter_upwards [h.eventually_lt_const (show (0:ℝ≥0∞)<1 by exact zero_lt_one)] with n hn
  intro u hu hd
  by_contra he
  let E := {ω | ε-e ≤ mass (P - emp n (counts X n ω))}
  have hsub : Set.univ ⊆ E ∪ Failure X F S test label ε n := by
    intro ω _
    by_cases hω : ε-e ≤ mass (P - emp n (counts X n ω))
    · exact Or.inl hω
    refine Or.inr ⟨u,hu,?_,he⟩
    rw [show emp n u - emp n (counts X n ω) =
        (emp n u - P) + (P - emp n (counts X n ω)) by abel]
    exact (mass_add _ _).trans (by linarith)
  have hle := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  rw [measure_univ] at hle
  exact hn.not_ge hle

def FullPair {ν : Measure Ω} {Q : Vec I} (X : Source μ P) (Y : Source ν Q)
    (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) : Prop :=
  ∀ ε : ℝ, 0 < ε → 2 * ε < mass (P-Q) →
    ∃ test : ∀ n, A → Γ n → Bool,
      Tendsto (fun n => μ (Failure X F S test true ε n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ν (Failure Y F S test false ε n)) atTop (𝓝 0)

theorem safe_of_full {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Q : Vec I} {X : Source μ P} {Y : Source ν Q}
    {F : Hist I →+ A} {S : ∀ n, Hist I →+ Γ n}
    (h : FullPair X Y F S) : Safe F S P Q := by
  intro e he hδ
  obtain ⟨ε,hε,hε'⟩ := exists_between (show e < mass (P-Q)/2 by linarith)
  obtain ⟨test,hx,hy⟩ := h ε (he.trans hε) (by linarith)
  filter_upwards [center_correct X hε hx, center_correct Y hε hy] with n ax ay
  intro u v hu hv h1 h2 hf hs
  have ha := ax u hu h1
  rw [hf,hs,ay v hv h2] at ha
  contradiction

end Certificate