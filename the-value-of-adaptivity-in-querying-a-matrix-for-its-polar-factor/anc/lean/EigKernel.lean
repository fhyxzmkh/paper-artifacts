import Resolvent
import Spectral
open Matrix Real MeasureTheory Finset Unitary
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

def sv (X : Mat) (i : I) :=
  √((posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i)

lemma sv_sq (X : Mat) (i : I) :
    sv X i ^ 2 = (posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i :=
  sq_sqrt ((posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i)

lemma sv_energy (X : Mat) : ∑ i, (sv X i)^2 = ∑ i, ∑ j, X i j ^ 2 := by
  simp_rw [sv_sq]
  have h := (posSemidef_conjTranspose_mul_self X).isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id,id_eq] at h
  rw [← h,
    conjTranspose_eq_transpose_of_trivial,Finset.sum_comm (f:=fun i j => X i j ^ 2)]
  simp [Matrix.trace,Matrix.mul_apply,sq]

lemma unitary_trace (U : unitaryGroup I ℝ) (Y : Mat) :
    (conjStarAlgAut ℝ _ U Y).trace = Y.trace := by
  rw [conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,Matrix.one_mul]

theorem res_spectral {t : ℝ} (ht : 0 < t) (X : Mat) :
    (res t X).trace = ∑ i, 1/(t^2+sv X i ^ 2) := by
  let h := (posSemidef_conjTranspose_mul_self X).isHermitian
  let U := h.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ _ U
  let D := diagonal (fun i => sv X i ^ 2)
  let C := diagonal (fun i => 1 / (t^2+sv X i ^ 2))
  have ha : Xᵀ*X = φ D := by
    refine Eq.trans (show Xᵀ*X = Xᴴ*X by rw [conjTranspose_eq_transpose_of_trivial]) ?_
    have hs := h.spectral_theorem
    simp only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] at hs
    simp only [D,sv_sq]
    exact hs
  have eq : (t^2 • (1:Mat) + D) * C = 1 := by
    rw [add_mul,Matrix.smul_mul,Matrix.one_mul]
    unfold D C
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply_eq,
        Matrix.one_apply_eq]
      field_simp
    · simp [hij]
  have hi : reg t X * φ C = 1 := by
    have h1 := congrArg φ eq
    rw [map_mul,map_add,map_smul,map_one] at h1
    rw [reg,ha]
    exact h1
  have hh : res t X = φ C := by
    calc
      _ = res t X * (reg t X * φ C) := by rw [hi,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,left_res ht,Matrix.one_mul]
  rw [hh,unitary_trace]
  simp [C,Matrix.trace]

def trKernel (X : Mat) (t : ℝ) := (Fintype.card I:ℝ) - t^2 * (res t X).trace

theorem trKernel_eq {t : ℝ} (ht : 0 < t) (X : Mat) :
    trKernel X t = ∑ i, resolventKernel (sv X i) t := by
  rw [trKernel,res_spectral ht,Finset.mul_sum,show (Fintype.card I:ℝ) = ∑ _i : I, (1:ℝ) by simp,
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold resolventKernel
  field_simp
  ring

end
end Polar

#print axioms Polar.sv_sq
#print axioms Polar.sv_energy
#print axioms Polar.unitary_trace
#print axioms Polar.res_spectral
#print axioms Polar.trKernel_eq
