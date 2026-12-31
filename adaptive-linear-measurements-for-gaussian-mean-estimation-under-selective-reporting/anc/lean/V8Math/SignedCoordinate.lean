import V8Math.SignedConditional
import V8Math.SignedDegree

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedCoordinate {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i

theorem signed_coordinate_at {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Fin n → ℝ) :
    (signedCoordinate i).symm (x,z) i = x := by
  change Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i x z i = x
  exact Fin.insertNth_apply_same _ _ _

theorem signed_coordinate_rest {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Fin n → ℝ)
    (j : Fin n) : (signedCoordinate i).symm (x,z) (i.succAbove j) = z j := by
  change Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i x z (i.succAbove j) = z j
  exact Fin.insertNth_apply_succAbove _ _ _ _

theorem signed_coordinate_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (signedCoordinate i).symm (standardG.prod (gaussianRows (Fin n)))
      (gaussianRows (Fin (n+1))) :=
  (measurePreserving_piFinSuccAbove (fun _ => standardG) i).symm

theorem signed_coordinate_row {n : ℕ} (i : Fin (n+1)) (x : ℝ) (z : Fin n → ℝ)
    (a : Fin (n+1) → ℝ) :
    rowRead a ((signedCoordinate i).symm (x,z)) = a i*x + rowRead (a ∘ i.succAbove) z := by
  unfold rowRead
  rw [Fin.sum_univ_succAbove _ i,signed_coordinate_at]
  simp_rw [signed_coordinate_rest,Function.comp_apply]

theorem signed_row_inner_rest {n : ℕ} (i : Fin (n+1)) (a v : Fin (n+1) → ℝ) :
    rowRead (a ∘ i.succAbove) (v ∘ i.succAbove) = rowRead a v-a i*v i := by
  unfold rowRead
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Function.comp_apply,add_sub_cancel_left]

def signedWeightedTotal {n : ℕ} (a v : Fin (n+1) → ℝ) (d p : ℝ) (z : Fin (n+1) → ℝ) :=
  rowRead v z * signedWeight d p (rowRead a z)

theorem signed_weighted_total_integrable {n : ℕ} (a v : Fin (n+1) → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (3/4)) :
    Integrable (signedWeightedTotal a v d p) (gaussianRows (Fin (n+1))) := by
  let w := fun z => signedWeight d p (rowRead a z)
  have hw : UniformBound w := ⟨capBiasUnit*√d,mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _),
    fun z => signedWeight_bound hp _⟩
  exact hw.mul_integrable ((signedWeight_meas d p).comp (rowRead_meas a))
    ((rowRead_lp standardG_memLp v).integrable (by norm_num))

theorem signed_weighted_total_coordinate {n : ℕ} (i : Fin (n+1))
    (a v : Fin (n+1) → ℝ) {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4))
    (ha : rowRead a a = 1) (hav : rowRead a v = 0)
    (hi : v i = 0 ∨ (a i)^2 = p) {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ z, signedWeightedTotal a v d p z*h (z i) ∂gaussianRows (Fin (n+1))) =
      (capBiasUnit*√d)*v i *
      (∫ x, x * (1-Real.exp (-p^2*x^2/(2*(1-p^2)))/((1-p^2)*√(1-p^2))) *
        h x ∂standardG) := by
  let F := fun z : Fin (n+1) → ℝ => signedWeightedTotal a v d p z*h (z i)
  have hb : UniformBound (fun z : Fin (n+1) → ℝ => h (z i)) :=
    ⟨1,zero_le_one,fun z => hh.bound _⟩
  have hF : Integrable F (gaussianRows (Fin (n+1))) :=
    hb.mul_integrable (hh.meas.comp (measurable_pi_apply _))
      (signed_weighted_total_integrable a v hp)
  let e := signedCoordinate i
  have he := signed_coordinate_preserving i
  have hf' := he.integrable_comp_of_integrable hF
  change (∫ z, F z ∂gaussianRows (Fin (n+1))) = _
  rw [← he.integral_comp' (f := e.symm) F]
  change (∫ z, (F ∘ e.symm) z ∂(standardG.prod (gaussianRows (Fin n)))) = _
  have hf'' : Integrable (F ∘ e.symm) (standardG.prod (gaussianRows (Fin n))) := hf'
  rw [integral_prod _ hf'']
  have hp' : p ∈ Ico (0:ℝ) 1 := ⟨hp.1,hp.2.trans_lt (by norm_num)⟩
  have hinner (x : ℝ) :
      (∫ z, (F ∘ e.symm) (x,z) ∂gaussianRows (Fin n)) =
        (capBiasUnit*√d)*v i *
        (x*(1-Real.exp (-p^2*x^2/(2*(1-p^2)))/((1-p^2)*√(1-p^2)))*h x) := by
    have hsplit (z : Fin n → ℝ) :
        (F ∘ e.symm) (x,z) = (v i*x+rowRead (v ∘ i.succAbove) z) *
          signedWeight d p (a i*x+rowRead (a ∘ i.succAbove) z) * h x := by
      unfold F signedWeightedTotal e
      rw [Function.comp_apply,signed_coordinate_at,signed_coordinate_row,signed_coordinate_row]
    simp_rw [hsplit]
    rw [integral_mul_const]
    have hrest : rowRead (a ∘ i.succAbove) (v ∘ i.succAbove) = -a i*v i := by
      rw [signed_row_inner_rest,hav,zero_sub,neg_mul]
    rcases hi with hv|hai
    · have hrest' : rowRead (a ∘ i.succAbove) (v ∘ i.succAbove) = 0 := by simp [hrest,hv]
      simp only [hv,zero_mul,zero_add]
      simp [signed_weight_inactive_conditional _ _ _ _ hp' hrest']
    · have hnorm : rowRead (a ∘ i.succAbove) (a ∘ i.succAbove) = 1-p := by
        rw [signed_row_inner_rest,ha,← sq,hai]
      rw [signed_weight_active_conditional _ _ _ _ _ _ hp' hai hnorm hrest]
      ring
  simp_rw [hinner]
  rw [integral_const_mul]

end
end V8.RealModel
