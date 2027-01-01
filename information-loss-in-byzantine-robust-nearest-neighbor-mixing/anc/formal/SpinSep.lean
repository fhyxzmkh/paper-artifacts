import SpinPath
open Filter Topology Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Group4

omit [Fintype ι] in
lemma spin_sq (P : ℕ) (hp : 0 < P) (U' : Finset ι) (g : ι → Group4)
    (mem : ∀ i, i ∈ U' ↔ g i=U) (r : ι → ℝ) (a s : ℝ) (hs : s^2=1)
    (i j : ι) :
    let b : ℝ := 42/100
    let X := doubleX P U' (spinAt ∘ r) a b s
    energy (X i-X j) = 2501/10000*chordSq (r i) (r j) +
      if (g i=U ↔ g j=U) then 0 else b^2+(b-2*a)^2 := by
  intro b X
  unfold X doubleX
  rw [twin_energy _ hp,←mul_sub,mul_pow,hs,one_mul]
  simp only [Function.comp_apply,spinAt,spin_diff,spin_energy,chordSq,sig,mem]
  by_cases l : g i=U <;> by_cases k : g j=U <;> simp [l,k] <;> ring

omit [Fintype ι] in
theorem spin_sep (P : ℕ) (hp : 0 < P) (U' : Finset ι) (g : ι → Group4)
    (mem : ∀ i, i ∈ U' ↔ g i=U) (r : ι → ℝ)
    (cl : ∀ i j, |chordSq (r i) (r j)-chord (g i) (g j)| < 1/10000)
    (a s : ℝ) (hs : s=1 ∨ s= -1)
    (i j k : ι) (hi : i ∉ U') (hj : j ∉ U') (hk : k ∈ U') :
    let X := doubleX P U' (spinAt ∘ r) a (42/100) s
    nuclear (X i-X j) ≤ 102/100 ∧ 102/100 < nuclear (X i-X k) := by
  dsimp only [doubleX]
  rw [twin_nuclear _ hp,twin_nuclear _ hp]
  simp only [sig,hi,hj,hk,ite_false,ite_true,sub_zero,sub_self,abs_zero,add_zero,zero_mul,
    Function.comp_apply,spinAt,spin_diff,spin_norm]
  have u : Real.sqrt (chordSq (r i) (r j)) ≤ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [chord_max (r i) (r j)]⟩)
  have e := grid_nuc (g i) (fun h => hi ((mem i).mpr h))
  have l : (119:ℝ)/100 < Real.sqrt (chordSq (r i) (r k)) := by
    have f := (abs_lt.mp (cl i k)).1
    rw [(mem k).mp hk] at f
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have h : (1:ℝ) ≤ Real.sqrt P := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast hp
  have q : |s*a-s*(a-42/100)| = 42/100 := by
    rw [←mul_sub,sub_sub_cancel,abs_mul]
    rcases hs with rfl|rfl <;> norm_num
  rw [q]
  unfold chordSq at u l
  constructor
  · linarith
  · nlinarith [abs_nonneg ((42:ℝ)/100-a-a),mul_nonneg (abs_nonneg ((42:ℝ)/100-a-a)) (Real.sqrt_nonneg P)]
end NNM
