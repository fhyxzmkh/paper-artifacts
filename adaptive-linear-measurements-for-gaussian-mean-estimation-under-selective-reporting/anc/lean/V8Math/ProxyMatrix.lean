import V8Math.ProxyCost
import V8Math.OrthoBlock

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {w : ℝ}

def Represents (B : J → I → ℝ) (C : I → I → ℝ) :=
  ∀ a j, (∑ i, B a i*C i j) = B a j

def proxyMatrix (B : J → I → ℝ) (w : ℝ) (i j : I) :=
  (gramEntry B j i + if i = j then (w-1)*leverage B j else 0)/proxyDen w (leverage B j)

theorem leverage_range (ho : OrthoRows B) (i : I) : leverage B i ∈ Icc (0:ℝ) 1 :=
  ⟨leverage_nonneg B i,ho.block.leverage_bound i⟩

theorem gram_represents (ho : OrthoRows B) : Represents B (gramEntry B) := by
  intro a j
  have h := congrFun (orth_mix_read ho (readColumn B j)) a
  simp_rw [gram_symm B _ j]
  exact h

theorem proxy_represents (ho : OrthoRows B) (hw : 0 < w) :
    Represents B (proxyMatrix B w) := by
  intro a j
  have hd := proxy_den hw (leverage_range ho j)
  have he : (∑ i, B a i * gramEntry B j i) = B a j :=
    congrFun (orth_mix_read ho (readColumn B j)) a
  simp only [proxyMatrix,← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,he]
  rw [div_eq_iff hd.ne',proxyDen]
  ring

omit [Fintype I] in
theorem proxy_diag (B : J → I → ℝ) (w : ℝ) (j : I) :
    proxyMatrix B w j j = proxyCost w (leverage B j) := by
  rw [proxyMatrix,gram_diag,ite_eq_left rfl,proxyCost]
  congr 1;ring

omit [Fintype I] in
theorem proxy_off (B : J → I → ℝ) (w : ℝ) {i j : I} (h : i ≠ j) :
    proxyMatrix B w i j = gramEntry B j i/proxyDen w (leverage B j) := by
  rw [proxyMatrix,ite_eq_right h,add_zero]

theorem gram_column_sq (ho : OrthoRows B) (j : I) :
    ∑ i ∈ Finset.univ.erase j, (gramEntry B j i)^2 = leverage B j*(1-leverage B j) := by
  have h := Finset.sum_erase_add Finset.univ (fun i => (gramEntry B j i)^2)
    (Finset.mem_univ j)
  rw [gram_diag,gramEntry_energy ho] at h
  linarith only [h]

theorem proxy_column_sq (ho : OrthoRows B) (w : ℝ) (j : I) :
    ∑ i ∈ Finset.univ.erase j, (proxyMatrix B w i j)^2 =
      leverage B j*(1-leverage B j)/proxyDen w (leverage B j)^2 := by
  rw [← gram_column_sq ho,Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => by
    rw [proxy_off _ _ (Finset.mem_erase.mp hi).1,div_pow]

end
end V8.RealModel
