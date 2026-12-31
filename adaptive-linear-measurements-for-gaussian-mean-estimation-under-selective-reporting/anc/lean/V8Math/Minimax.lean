import V8Math.Count

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- The paper's i.i.d. threshold-count experiment. For a fixed decoder
    the distribution of the vector is p^n. -/
def iidLosses (n : ℕ) (ε t : ℝ) (d : ℕ → ℝ) : Set ℝ :=
  {x | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ p : Measure ℝ, InBand μ ε p ∧
    x = ∫ y, (d (hits (fun i (y : Fin n → ℝ) => y i) t y) - μ)^2
        ∂Measure.pi (fun _ : Fin n => p)}

theorem iidLosses_nonempty (n : ℕ) {ε : ℝ} (he : 0 ≤ ε) (t : ℝ) (d : ℕ → ℝ) :
    (iidLosses n ε t d).Nonempty :=
  ⟨_,0,⟨by norm_num,by norm_num⟩,gaussianReal 0 1,gaussian_in_band 0 he,rfl⟩

theorem iidLosses_bounded (n : ℕ) (ε t : ℝ) (d : ℕ → ℝ) :
    BddAbove (iidLosses n ε t d) := by
  obtain ⟨M,hM⟩ := ((Set.finite_Iic n).image (fun k => (|d k|+1)^2)).bddAbove
  refine ⟨M,?_⟩
  rintro _ ⟨μ,hμ,p,hp,rfl⟩
  let inst : IsProbabilityMeasure p := hp.1
  let P := Measure.pi (fun _ : Fin n => p)
  let Y (i : Fin n) (y : Fin n → ℝ) := y i
  have hi := test_integrable P (Y:=Y) (fun i => measurable_pi_apply i) t (fun k => (d k - μ)^2)
  apply le_trans (integral_mono hi (integrable_const M) _)
  · simp
  intro y
  let k := hits Y t y
  have h : (|d k|+1)^2 ≤ M := hM ⟨k,hits_bound Y t y,rfl⟩
  apply le_trans _ h
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self _)
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_le.mpr hμ))

/-- R(C_t). Every decoder from the discrete count space is measurable. -/
def countRisk (n : ℕ) (ε t : ℝ) :=
  sInf (Set.range (fun d : ℕ → ℝ => sSup (iidLosses n ε t d)))

theorem countRisk_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2)) (t : ℝ) :
    countRisk n ε t ≤ sSup (countLosses n ε t) := by
  let d := estimate n ε t
  have lb : BddBelow (Set.range (fun f : ℕ → ℝ => sSup (iidLosses n ε t f))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,rfl⟩
    obtain ⟨x,hx⟩ := iidLosses_nonempty n he.1 t f
    apply le_trans _ (le_csSup (iidLosses_bounded _ _ _ _) hx)
    obtain ⟨μ,_,p,_,rfl⟩ := hx
    exact integral_nonneg fun _ => sq_nonneg _
  apply (csInf_le lb (Set.mem_range_self d)).trans
  apply csSup_le (iidLosses_nonempty n he.1 t d)
  rintro x ⟨μ,hμ,p,hp,rfl⟩
  apply le_csSup (count_bounded hn he t)
  exact ⟨μ,hμ,fun _ => p,fun _ => hp,rfl⟩

end
end V8.RealModel
