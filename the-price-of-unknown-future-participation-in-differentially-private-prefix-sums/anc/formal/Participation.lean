import WeightedDepth
open Finset Real
noncomputable section
namespace Roster.Depth
open Scan Draw Oracle Transfer
variable {T : ℕ}

structure Domain where
  U : Type
  inst : Fintype U

instance (σ : Domain) : Fintype σ.U := σ.inst

/-- A finite user universe, allowing several users at the same time. -/
structure Book (σ : Domain) (T : ℕ) where
  hits : σ.U → Finset (Fin T)
  active : ∀ i, ∃ u, i ∈ hits u

variable {σ : Domain}
def Tested (L : Book σ T) (B : Mat T) :=
  Scan.Sym B ∧ Positive B ∧
  ∀ (u : σ.U) (z : Fin T → ℝ), (∀ t, |z t| ≤ 1) →
    Covers B (fun j => ∑ t ∈ L.hits u, z t * (if t ≤ j then 1 else 0))

def AllOK (L : Book σ T) (B : Mat T) : Prop := ∀ u, OneOK (L.hits u) B

theorem project {L : Book σ T} {A : Noise T} (pd : Positive A.mat)
    (h : AllOK L A.mat) : Tested L A.mat := by
  refine ⟨A.sym,pd,?_⟩
  intro u z hz
  obtain ⟨v,eq,cap⟩ := h u 1 (fun _ => z) (by
    intro t
    simpa using (sq_le_one_iff_abs_le_one _).mpr (hz t))
  rw [Fin.sum_univ_one,eq] at cap
  exact ⟨v 0,eq 0,cap⟩

theorem singletons {L : Book σ T} {B : Mat T} (h : Tested L B) :
    ∃ A : Factor T, cov A.H = B ∧ ∀ i, energy (A.Q i) ≤ 1 := by
  obtain ⟨H,hl,rfl⟩ := cholesky B h.1 h.2.1
  have ev (i : Fin T) : Covers (cov H) (fun t => if i ≤ t then 1 else 0) := by
    obtain ⟨u,hi⟩ := L.active i
    let z := fun t => if t=i then (1:ℝ) else 0
    have e := h.2.2 u z (by intro t; unfold z; split <;> norm_num)
    have eq (j : Fin T) : (∑ t ∈ L.hits u, z t * (if t ≤ j then 1 else 0)) =
        if i ≤ j then (1:ℝ) else 0 := by
      rw [sum_eq_single_of_mem i hi (fun t _ ne => by simp [z,ne])]
      simp [z]
    simp_rw [eq] at e
    exact e
  choose Q eq le using fun i => pull H (ev i)
  exact ⟨⟨H,Q,hl.1,hl.2,fun t i => congrFun (eq i) t⟩,rfl,le⟩

theorem diag_lower {L : Book σ T} {B : Mat T} (h : Tested L B) : (T:ℝ) ≤ trace B := by
  obtain ⟨A,e,le⟩ := singletons h
  rw [← e]
  calc
    (T:ℝ) = ∑ _ : Fin T, (1:ℝ) := by simp
    _ ≤ trace (cov A.H) := by
      apply sum_le_sum
      intro i _
      have cs : (dot (A.H i) (A.Q i))^2 ≤ energy (A.H i) :=
        (sum_mul_sq_le_sq_mul_sq univ (A.H i) (A.Q i)).trans
          (mul_le_of_le_one_right (enn _) (le i))
      simpa [cov,energy,dot,pow_two] using
        (show (1:ℝ) ≤ energy (A.H i) by simpa [A.decode] using cs)

#print axioms singletons
#print axioms diag_lower
end Roster.Depth
