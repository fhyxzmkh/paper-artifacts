import SpinPath
open Filter Topology Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Group4

lemma chord_same (x : ℝ) : chordSq x x = 0 := by simp [chordSq]

lemma chord_local (x : ℝ → ℝ) (h : Continuous x) (y δ : ℝ) (e : x 0 = y) (p : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), chordSq (x t) y < δ^2 := by
  have c : Continuous (fun t => chordSq (x t) y) := by
    unfold chordSq cx cy
    fun_prop (disch := intros; positivity)
  have z : chordSq (x 0) y < δ^2 := by rw [e,chord_same]; positivity
  exact c.continuousWithinAt.eventually (Iio_mem_nhds z)

omit [DecidableEq ι] in
theorem stable_spin (g : ι → Group4) (δ : ℝ) (pos : 0 < δ) :
    ∃ r : ι → ℝ, Function.Injective r ∧
      (∀ i j, |chordSq (r i) (r j)-chord (g i) (g j)| < 1/10000) ∧
      ∀ i, g i = A1 → chordSq (r i) (seed4 A1) < δ^2 := by
  let Y := jitter (seed4 ∘ g)
  have c (i : ι) : Continuous (fun t => Y t i) := by unfold Y jitter; fun_prop
  have v : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, |chordSq (Y t i) (Y t j)-chord (g i) (g j)| < 1/10000 := by
    simp only [eventually_all]
    intro i j
    have e : Continuous (fun t => |chordSq (Y t i) (Y t j)-chord (g i) (g j)|) :=
      ((chord_cont.comp ((c i).prodMk (c j))).sub continuous_const).abs
    exact e.continuousWithinAt.eventually (Iio_mem_nhds (by
      norm_num [Y,jitter,chord_at]))
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, g i=A1 → chordSq (Y t i) (seed4 A1) < δ^2 := by
    simp only [eventually_all]
    intro i hi
    exact chord_local (fun t => Y t i) (c i) _ _ (by simp [Y,jitter,hi]) pos
  obtain ⟨t,h,l,w⟩ := ((split_seeds g).and (v.and u)).exists
  exact ⟨Y t,h,l,w⟩

lemma safe_gap (x y : ℝ) (p : 0 ≤ x) (u : y < 1002/1000)
    (gap : x+604/100000 < y) : Real.sqrt x + 3/1000 < Real.sqrt y := by
  have l := ordinary_gap x y (1002/4000) (604/100000) p gap.le
    (by linarith) (by norm_num) (by norm_num)
  apply lt_of_lt_of_le _ l
  apply add_lt_add_right
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1002/4000 by norm_num)]
end NNM
