import Lower
open Finset
noncomputable section
namespace NNM
variable {ι : Type} [DecidableEq ι]
lemma two (H D : Finset ι) (sub : D ⊆ H) (x : ι → ℝ) (u v : ℝ)
    (l : ∀ i ∈ H \ D, x i = u) (r : ∀ i ∈ D, x i = v) :
    ∑ i ∈ H, x i = ((H \ D).card : ℝ)*u + D.card*v := by
  rw [← sum_sdiff sub,sum_congr rfl l,sum_congr rfl r,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def cluster (D : Finset ι) (C V : E) (i : ι) := C + if i ∈ D then V else 0

theorem moments (H D : Finset ι) (sub : D ⊆ H) (C V : E) (unit : ‖V‖ = 1)
    (m f h : ℝ) (mc : ((H \ D).card : ℝ) = m) (fc : (D.card : ℝ) = f)
    (hc : (H.card : ℝ) = h) (p : 0 < h) :
    (∑ i ∈ H, ∑ j ∈ H, ‖cluster D C V i - cluster D C V j‖) = 2*m*f ∧
    (∑ i ∈ H, ‖cluster D C V i - avg H (cluster D C V)‖^2) = m*f/h := by
  have mf : m+f=h := by rw [←mc,←fc,←hc,←Nat.cast_add,card_sdiff_add_card_eq_card sub]
  have mu : avg H (cluster D C V) = C + (f/h) • V := by
    have eq : H.filter (fun i => i ∈ D) = D := by
      ext i; simp only [mem_filter]; exact ⟨And.right, fun a => ⟨sub a,a⟩⟩
    simp only [avg,cluster,sum_add_distrib,←sum_filter,eq,sum_const,←Nat.cast_smul_eq_nsmul ℝ,
      hc,fc,smul_add,smul_smul,inv_mul_cancel₀ p.ne',one_smul,div_eq_inv_mul]
  constructor
  · rw [two H D sub _ f m,mc,fc]
    · ring
    · intro i hi
      rw [two H D sub _ 0 1,mc,fc]
      · ring
      · intro j hj; simp [cluster,(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2]
      · intro j hj; simp [cluster,(mem_sdiff.mp hi).2,hj,unit]
    · intro i hi
      rw [two H D sub _ 1 0,mc,fc]
      · ring
      · intro j hj; simp [cluster,hi,(mem_sdiff.mp hj).2,unit]
      · intro j hj; simp [cluster,hi,hj]
  · rw [mu,two H D sub _ ((f/h)^2) ((1-f/h)^2),mc,fc]
    · field_simp
      rw [←mf]; ring
    · intro i hi
      simp [cluster,(mem_sdiff.mp hi).2,norm_smul,unit,Real.norm_eq_abs]
      rw [←abs_div,sq_abs]
    · intro i hi
      have eq : cluster D C V i - (C+(f/h) • V) = (1-f/h) • V := by
        simp [cluster,hi,sub_smul]
      rw [eq,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
end NNM
