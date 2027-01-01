import RateSlab
open Matrix Finset
noncomputable section
namespace NNM

variable {ι : Type} [DecidableEq ι]

def pairSum {I : Type} [Fintype I] (H : Finset ι) (X : ι → Sq I) :=
  ∑ i ∈ H, ∑ j ∈ H, Real.sqrt (energy (X i-X j))

def devSum {I : Type} [Fintype I] (H : Finset ι) (X : ι → Sq I) :=
  ∑ i ∈ H, energy (X i-center H X)

theorem slab_moments (P : ℕ) (D U H : Finset ι)
    (sub : D ⊆ H) (dis : ∀ i ∈ H, i ∉ U)
    (a b s : ℝ) (pos : 0 < (H.card:ℝ)) :
    let X := gang P U a b (level D U) s
    pairSum H X = 2*((H \ D).card : ℝ)*D.card ∧
    devSum H X = ((H \ D).card:ℝ)*D.card/H.card := by
  let v := cluster D (0:ℝ) 1
  have e (i : ι) (hi : i ∈ H) : level D U i = v i := by
    simp [v,cluster,level,dis i hi]
  have eq (i : ι) (hi : i ∈ H) :
      gang P U a b (level D U) s i = slab P (s*a) (v i) := by
    simp [gang,sig,dis i hi,e i hi]
  have c : center H (gang P U a b (level D U) s) = slab P (s*a) (avg H v) := by
    rw [slab_mean _ _ _ _ _ _ _ dis pos,sum_congr rfl e]
    rfl
  obtain ⟨u,w⟩ := moments H D sub (0:ℝ) 1 (by simp) _ _ _ rfl rfl rfl pos
  dsimp only
  constructor
  · rw [←u]
    unfold pairSum
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [eq i hi,eq j hj,slab_sub,slab_energy]
    simp [Real.sqrt_sq_eq_abs,Real.norm_eq_abs,v]
  · rw [←w]
    unfold devSum
    refine sum_congr rfl fun i hi => ?_
    rw [c,eq i hi,slab_sub,slab_energy]
    simp [Real.norm_eq_abs,v]
end NNM
