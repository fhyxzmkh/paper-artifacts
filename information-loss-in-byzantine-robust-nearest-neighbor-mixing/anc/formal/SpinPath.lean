import Spin
import SpinGrid
open Filter Topology Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Group4

def seed4 : Group4 → ℝ
  | A0 => 1
  | A1 => 6/5
  | D => -1
  | U => 23

def cx (r : ℝ) := (1-r^2)/(1+r^2)
def cy (r : ℝ) := 2*r/(1+r^2)

lemma circle_eq (r : ℝ) : cx r ^ 2 + cy r ^ 2 = 1 := by
  unfold cx cy
  field_simp
  ring

lemma spin_inj : Function.Injective (fun r => spin (cx r) (cy r)) := by
  have e (r : ℝ) : cy r = r*(1+cx r) := by unfold cy cx; field_simp; ring
  have p (r : ℝ) : 0 < 1+cx r := by
    unfold cx
    field_simp
    <;> linarith
  intro a b h
  have x := congrArg (fun A : Sq (Fin 2) => A 0 0) h
  have y := congrArg (fun A : Sq (Fin 2) => A 1 0) h
  simp [spin] at x y
  have xx : cx a = cx b := by linarith
  have yy : cy a = cy b := by linarith
  rw [e,e,xx] at yy
  exact mul_right_cancel₀ (p b).ne' yy

lemma seed_coord (i : Group4) : cx (seed4 i) = -baseY i ∧ cy (seed4 i) = baseX i := by
  cases i <;> norm_num [cx,cy,seed4,baseX,baseY]

def spinAt (r : ℝ) := spin (cx r) (cy r)
def chordSq (r u : ℝ) := (cx r-cx u)^2+(cy r-cy u)^2

lemma chord_at (i j : Group4) : chordSq (seed4 i) (seed4 j) = chord i j := by
  rw [chordSq,(seed_coord i).1,(seed_coord i).2,(seed_coord j).1,(seed_coord j).2,chord]
  ring

lemma chord_max (r u : ℝ) : chordSq r u ≤ 4 := by
  unfold chordSq
  nlinarith [circle_eq r,circle_eq u,sq_nonneg (cx r+cx u),sq_nonneg (cy r+cy u)]

lemma chord_cont : Continuous (fun q : ℝ × ℝ => chordSq q.1 q.2) := by
  unfold chordSq cx cy
  fun_prop (disch := intros; positivity)

omit [DecidableEq ι] in
theorem split_seeds (g : ι → Group4) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (jitter (seed4 ∘ g) t) := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      jitter (seed4 ∘ g) t i ≠ jitter (seed4 ∘ g) t j := by
    simp only [eventually_all]
    intro i j ne
    have slope : (2:ℝ)^(Fintype.equivFin ι i).val - 2^(Fintype.equivFin ι j).val ≠ 0 := by
      exact sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.ne
        (fun eq => ne ((Fintype.equivFin ι).injective (Fin.ext eq))))
    filter_upwards [eventually_quad _ (seed4 (g i)-seed4 (g j)) 0 slope] with t q
    intro e
    apply q
    simp only [jitter,Function.comp_apply] at e
    linear_combination t * e
  exact h.mono fun _ u _ _ e => Classical.byContradiction fun ne => u _ _ ne e
end NNM
