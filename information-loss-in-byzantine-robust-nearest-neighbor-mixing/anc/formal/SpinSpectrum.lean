import SpinPath
import IsoSpectrum
open Matrix Finset
noncomputable section
namespace NNM

lemma extend_unit {I : Type} [Fintype I] [DecidableEq I] {D : Sq I} (d : IsUnit D)
    (P : ℕ) (a : ℝ) (nz : a ≠ 0) : IsUnit (extendSq P D a) := by
  obtain ⟨B,h⟩ := d.exists_left_inv
  have e : blockPair B (a⁻¹ • (1 : Sq (Fin P))) * extendSq P D a = 1 := by
    simp [extendSq,blockPair,fromBlocks_multiply,h,smul_smul,nz,fromBlocks_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse e)

lemma spin_spec (r : ℝ) (f : ℝ → ℝ) :
    gramDiag (spinAt r) ∧ specSum (spinAt r) f = f (1/4)+f (1/10000) := by
  constructor
  · intro i j ne
    rw [spinAt,spin_gram]
    fin_cases i <;> fin_cases j <;> simp_all
  rw [specSum,spinAt,spin_gram,circle_eq]
  simp [Fin.sum_univ_two]

variable {ι : Type} [DecidableEq ι]
theorem full_spin (P : ℕ) (hp : 0 < P) (U : Finset ι) (r : ι → ℝ) (a b s : ℝ)
    (ha : 0 < a) (hb : a < b) (hs : s^2=1) (i : ι) (f : ℝ → ℝ) :
    let X := doubleX P U (spinAt ∘ r) a b s i
    IsUnit X ∧ gramDiag X ∧ specSum X f = f (1/4) + f (1/10000) +
      P*f (((b-a)/Real.sqrt P)^2) + P*f ((a/Real.sqrt P)^2) := by
  dsimp only [doubleX,twin,Function.comp_apply]
  refine ⟨?_,extend_diag _ _ _ (extend_diag _ _ _ (spin_spec _ f).1),?_⟩
  · have h : s ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
    have q : Real.sqrt P ≠ 0 := by positivity
    apply extend_unit
    · apply extend_unit
      · exact spin_unit _ _ (circle_eq _)
      · apply div_ne_zero _ q
        split <;> linarith
    · apply div_ne_zero _ q
      apply mul_ne_zero h
      unfold sig
      split <;> linarith
  rw [extend_spec,extend_spec,←pow_two,←pow_two,(spin_spec _ f).2]
  by_cases h : i ∈ U
  · simp only [sig,h,ite_true,div_pow,mul_pow,hs,one_mul,show (a-b)^2=(b-a)^2 by ring]
    ring
  simp only [sig,h,ite_false,sub_zero,div_pow,mul_pow,hs,one_mul]

lemma double_inj (P : ℕ) (U : Finset ι) (r : ι → ℝ) (inj : Function.Injective r) (a b s : ℝ) :
    Function.Injective (doubleX P U (spinAt ∘ r) a b s) := by
  intro i j e
  exact inj (spin_inj (fromBlocks_inj.mp (fromBlocks_inj.mp e).1).1)
end NNM
