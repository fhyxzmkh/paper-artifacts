import V8Math.PathSeparation
import V8Math.GramCausal

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n m : ℕ} {A : Fin m → I → ℝ} {B : Fin n → I → ℝ}

def designLeverage (A : Fin m → I → ℝ) := leverage (gramSlots A)
def designPrice (A : Fin m → I → ℝ) (w : ℝ) := ∑ i, proxyCost w (designLeverage A i)

theorem silent_orth (A : Fin m → I → ℝ) (x : I → ℝ) :
    SilentAt A x ↔ ∀ v ∈ Set.range (rowMix A), rowRead v x = 0 := by
  constructor
  · rintro h _ ⟨y,rfl⟩
    rw [rowRead_mix,show (fun j => rowRead (A j) x) = 0 from funext h]
    simp [rowRead]
  exact fun h i => h _ (row_mem_mix A i)

theorem residual_span (he : SameRowSpace A B) : residualMap A = residualMap B := by
  have hs (x : I → ℝ) : SilentAt A x ↔ SilentAt B x := by
    rw [silent_orth,silent_orth,show Set.range (rowMix A) = Set.range (rowMix B) from he]
  have h := residualMap_spec B
  exact (residualMap_spec A).unique ⟨h.symmetric,fun x => (hs _).mpr (h.silent x),
    fun x hx => h.fix _ ((hs _).mp hx)⟩

theorem design_leverage_eq (he : SameRowSpace A B) (ho : OrthoRows B) :
    designLeverage A = leverage B := by
  funext i
  have h := (gramSlots_block A).residual (unitRow i)
  rw [gramSlots_residual,residual_span he,ho.block.residual,spanPart_unit,spanPart_unit] at h
  exact ((projectionRow_diag _ _).symm.trans
    (congrFun (sub_right_inj.mp h).symm i)).trans (projectionRow_diag _ _)

theorem design_price_eq (he : SameRowSpace A B) (ho : OrthoRows B) (w : ℝ) :
    designPrice A w = projectionPrice B w := by
  rw [designPrice,design_leverage_eq he ho];rfl

theorem design_leverage_range (A : Fin m → I → ℝ) (i : I) :
    designLeverage A i ∈ Icc (0:ℝ) 1 :=
  ⟨leverage_nonneg _ _,(gramSlots_block A).leverage_bound _⟩

theorem design_trace (A : Fin m → I → ℝ) : (∑ i, designLeverage A i) ≤ (m:ℝ) := by
  simpa only [designLeverage,Fintype.card_fin] using (gramSlots_block A).trace_bound

theorem design_price_range (A : Fin m → I → ℝ) {w : ℝ} (hw : w ∈ Ioc (0:ℝ) 1) :
    designPrice A w ∈ Icc (0:ℝ) m :=
  ⟨Finset.sum_nonneg fun i _ => (proxy_bounds hw (design_leverage_range A i)).1,
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (proxy_bounds hw (design_leverage_range A i)).2)).trans (design_trace A)⟩

theorem design_leverage_meas (m : ℕ) (i : I) :
    Measurable (fun A : Fin m → I → ℝ => designLeverage A i) :=
  Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ =>
    ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp (gramSlots_meas m))).pow_const (2:ℕ))

theorem design_price_meas (m : ℕ) (w : ℝ) :
    Measurable (fun A : Fin m → I → ℝ => designPrice A w) := by
  apply Finset.measurable_sum
  intro i _
  have hm := design_leverage_meas m i
  unfold proxyCost proxyDen
  fun_prop

end
end V8.RealModel
