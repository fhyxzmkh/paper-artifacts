import GraphReadout
import Decoder
open Matrix Finset
noncomputable section
namespace NNM

abbrev Panel (P : ℕ) := Sq (Fin P ⊕ Unit)

def slab (P : ℕ) (x y : ℝ) : Panel P :=
  blockPair (x • (1 : Sq (Fin P))) (y • (1 : Sq Unit))

lemma slab_sub (P : ℕ) (x y z w : ℝ) :
    slab P x y - slab P z w = slab P (x-z) (y-w) := by
  rw [slab,slab,slab,joint_sub,sub_smul,sub_smul]

lemma slab_product (P : ℕ) (x y z w : ℝ) :
    (slab P x y)ᵀ * slab P z w = slab P (x*z) (y*w) := by
  simp [slab,blockPair,fromBlocks_transpose,fromBlocks_multiply,smul_smul,mul_comm]

lemma slab_energy (P : ℕ) (x y : ℝ) : energy (slab P x y) = P*x^2+y^2 := by
  rw [energy,slab_product]
  simp [trace,slab,blockPair,Fintype.sum_sum_type,sq]

variable {ι : Type} [DecidableEq ι]

def gang (P : ℕ) (U : Finset ι) (a b : ℝ) (v : ι → ℝ) (s : ℝ) (i : ι) :=
  slab P (s*sig U a b i) (v i)

theorem gang_cross (P : ℕ) (U : Finset ι) (a b : ℝ) (v : ι → ℝ) (i j : ι) :
    (gang P U a b v 1 i)ᵀ * gang P U a b v 1 j =
    (gang P U a b v (-1) i)ᵀ * gang P U a b v (-1) j := by
  simp [gang,slab_product]

def center {I : Type} (H : Finset ι) (X : ι → Sq I) : Sq I :=
  (H.card : ℝ)⁻¹ • ∑ i ∈ H, X i

lemma slab_center (P : ℕ) (U H : Finset ι) (a b : ℝ) (v : ι → ℝ) (s : ℝ) :
    center H (gang P U a b v s) =
    slab P ((H.card : ℝ)⁻¹ * (s * ∑ i ∈ H, sig U a b i))
      ((H.card : ℝ)⁻¹ * ∑ i ∈ H, v i) := by
  ext (i|i) (j|j) <;>
    simp [center,gang,slab,blockPair,Matrix.sum_apply,mul_sum,sum_mul,mul_assoc]

theorem slab_cancel (P : ℕ) (U H : Finset ι) (a b : ℝ) (v : ι → ℝ)
    (inc : U ⊆ H) (bal : (H.card:ℝ)*a = U.card*b) :
    center H (gang P U a b v 1) = center H (gang P U a b v (-1)) := by
  rw [slab_center,slab_center,cancel U H a b inc bal]
  simp

theorem slab_mean (P : ℕ) (U H : Finset ι) (a b : ℝ) (v : ι → ℝ) (s : ℝ)
    (dis : ∀ i ∈ H, i ∉ U) (p : 0 < (H.card:ℝ)) :
    center H (gang P U a b v s) =
      slab P (s*a) ((H.card : ℝ)⁻¹ * ∑ i ∈ H, v i) := by
  have eq : ∑ i ∈ H, sig U a b i = (H.card:ℝ)*a := by
    rw [sum_congr rfl (g:=fun _ => a) (fun i hi => by simp [sig,dis i hi])]
    simp
  rw [slab_center,eq]
  congr 1
  field_simp
end NNM
