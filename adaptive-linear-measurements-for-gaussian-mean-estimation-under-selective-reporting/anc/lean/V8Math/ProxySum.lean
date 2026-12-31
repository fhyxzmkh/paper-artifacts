import V8Math.ProxyMatrix

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {w : ℝ}

def diagonalPrice (C : I → I → ℝ) := ∑ i, C i i ^2
def mixingPrice (C : I → I → ℝ) := ∑ j, ∑ i ∈ Finset.univ.erase j, C i j ^2
def projectionPrice (B : J → I → ℝ) (w : ℝ) := ∑ i, proxyCost w (leverage B i)

theorem diagonal_nonneg (C : I → I → ℝ) : 0 ≤ diagonalPrice C :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mixing_nonneg (C : I → I → ℝ) : 0 ≤ mixingPrice C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gram_prices (ho : OrthoRows B) :
    diagonalPrice (gramEntry B) = ∑ i, leverage B i ^2 ∧
    mixingPrice (gramEntry B) = ∑ i, leverage B i*(1-leverage B i) := by
  constructor
  · simp only [diagonalPrice,gram_diag]
  unfold mixingPrice
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [gram_symm B _ j]
  exact gram_column_sq ho _

theorem gram_total (ho : OrthoRows B) :
    diagonalPrice (gramEntry B)+mixingPrice (gramEntry B) = Fintype.card J := by
  rw [(gram_prices ho).1,(gram_prices ho).2,← Finset.sum_add_distrib,← leverage_trace ho]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem proxy_total (ho : OrthoRows B) (hw : 0 < w) :
    diagonalPrice (proxyMatrix B w)+w*mixingPrice (proxyMatrix B w) = projectionPrice B w := by
  rw [diagonalPrice,mixingPrice,Finset.mul_sum,← Finset.sum_add_distrib,projectionPrice]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proxy_diag,proxy_column_sq ho]
  exact proxy_energy hw (leverage_range ho _)

theorem proxy_at_most_rank (ho : OrthoRows B) (hw : w ∈ Ioc (0:ℝ) 1) :
    projectionPrice B w ∈ Icc (0:ℝ) (Fintype.card J) := by
  rw [← leverage_trace ho]
  exact ⟨Finset.sum_nonneg fun i _ => (proxy_bounds hw (leverage_range ho i)).1,
    Finset.sum_le_sum fun i _ => (proxy_bounds hw (leverage_range ho i)).2⟩

theorem proxy_away (ho : OrthoRows B) (hw : 0 < w) {η : ℝ} (he : 0 < η)
    (hc : ∀ i, leverage B i ≤ 1-η) :
    projectionPrice B w ≤ w*Fintype.card J/η := by
  rw [← leverage_trace ho,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  apply div_le_div_of_nonneg_left (mul_nonneg hw.le (leverage_nonneg _ _)) he
  unfold proxyDen
  linarith only [hc i,mul_nonneg hw.le (leverage_nonneg B i)]

end
end V8.RealModel
