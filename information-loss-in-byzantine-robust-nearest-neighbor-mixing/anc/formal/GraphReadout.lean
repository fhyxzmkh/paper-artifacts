import FixedPair
open Matrix Finset
noncomputable section
namespace NNM

variable {ι : Type} [Fintype ι]

theorem graph_recovery (W : ι → ι → ℝ) (w : ι → ℝ) (h : ¬missing W w) :
    ∃ a : ι → ℝ, ∀ (I : Type) (X : ι → Sq I),
      (∑ i, a i • ∑ j, W i j • X j) = ∑ j, w j • X j := by
  unfold missing at h
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (not_not.mp h)
  have f (j : ι) : w j = ∑ i, a i * W i j := by
    have u := congrArg (fun v : EuclideanSpace ℝ ι => v j) e
    simpa [coeffVec] using u.symm
  refine ⟨a,?_⟩
  intro I X
  simp only [Finset.smul_sum,smul_smul,f,Finset.sum_smul]
  rw [sum_comm]

lemma energy_entries (D : Sq ι) : energy D = ∑ i, ∑ j, (D j i)^2 := by
  simp [energy,trace,Matrix.mul_apply,sq]

lemma energy_bounds (A B : Sq ι) :
    0 ≤ energy (A-B) ∧ energy (A-B) ≤ 2*energy A + 2*energy B := by
  simp only [energy_entries,Matrix.sub_apply]
  constructor
  · positivity
  simp only [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (A j i+B j i)]

lemma fixed_radius [DecidableEq ι] (k : ℕ) (hk : 0 < k) (t : ℝ) (A : Sq (ι ⊕ Tail k))
    (h : Aᵀ * A = blockPair (1 : Sq ι) ((tileScale k t)^2 • (1 : Sq (Tail k)))) :
    energy A = (Fintype.card ι : ℝ) + t^2 := by
  unfold energy
  rw [h]
  simp [trace,blockPair,Fintype.sum_sum_type,Matrix.diag_apply,Tail]
  linarith [tile_budget k hk t]

theorem ordinary_gap (x y R δ : ℝ) (p : 0 ≤ x) (h : x+δ ≤ y)
    (u : y ≤ 4*R) (r : 0 < R) (d : 0 < δ) :
    Real.sqrt x + δ / (4*Real.sqrt R) ≤ Real.sqrt y := by
  have q : 0 ≤ y := by linarith
  have a := Real.sqrt_le_sqrt (show x ≤ y by linarith)
  have b : Real.sqrt y ≤ 2 * Real.sqrt R := by
    nlinarith [Real.sq_sqrt q,Real.sq_sqrt r.le,Real.sqrt_nonneg R]
  rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr a)
    (show 0 ≤ 4*Real.sqrt R-(Real.sqrt x+Real.sqrt y) by linarith),
    Real.sq_sqrt p,Real.sq_sqrt q]
end NNM
