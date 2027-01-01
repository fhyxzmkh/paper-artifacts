import SpinStable
import SpinSep
open Filter Topology Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Group4

omit [Fintype ι] in
theorem spin_gap (P : ℕ) (hp : 0 < P) (U' : Finset ι) (g : ι → Group4)
    (mem : ∀ i, i ∈ U' ↔ g i=U) (r : ι → ℝ)
    (cl : ∀ i j, |chordSq (r i) (r j)-chord (g i) (g j)| < 1/10000)
    (a s : ℝ) (ha : 0 < a) (ub : 2*a ≤ 42/100) (hs : s^2=1)
    (i j k : ι) (hj : g j ≠ excludes (g i)) (hk : g k = excludes (g i)) :
    let X := doubleX P U' (spinAt ∘ r) a (42/100) s
    Real.sqrt (energy (X i-X j)) + 3/1000 < Real.sqrt (energy (X i-X k)) := by
  intro X
  let z := (42/100:ℝ)^2+(42/100-2*a)^2
  have p : 0 ≤ z := by unfold z; positivity
  have b : z ≤ 2*(42/100)^2 := by unfold z; nlinarith
  have e (l : ι) : |energy (X i-X l) - marginSq z (g i) (g l)| < 3/100000 := by
    have f : energy (X i-X l) = _ := spin_sq P hp U' g mem r a s hs i l
    rw [f,marginSq,abs_lt]
    unfold z
    obtain ⟨l1,l2⟩ := abs_lt.mp (cl i l)
    constructor <;> linarith
  have u := (grid_bound z p b (g i) (g k)).1
  have v := (grid_bound z p b (g i) (g j)).2 hj
  rw [←hk] at v
  apply safe_gap _ _ (energy_bounds _ _).1
  · linarith [(abs_lt.mp (e k)).2]
  · linarith [(abs_lt.mp (e j)).2,(abs_lt.mp (e k)).1]
end NNM
