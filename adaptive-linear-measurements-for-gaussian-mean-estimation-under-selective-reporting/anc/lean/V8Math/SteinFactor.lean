import V8Math.SteinRelative

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem ramp_shift_factor {t : ℝ} (ht : |t| ≤ 0.012) (d x a : ℝ) :
    rampShift t d (-a) x =
      exp (log (millDensity t d (x+a))-log (millDensity t d x))*
        exp (-(a*x)-a^2/2) := by
  have h₁ := millDensity_pos ht d x
  have h₂ := phi_pos x
  rw [rampShift,sub_neg_eq_add,rampPDF_eq,rampPDF_eq,exp_sub,exp_log (millDensity_pos ht _ _),exp_log h₁]
  have he : phi (x+a) = phi x * exp (-(a*x)-a^2/2) := by
    rw [phi_eq,phi_eq,mul_assoc,← exp_add]
    congr 2
    ring
  rw [he]
  field_simp

theorem RampField.shift_factor (r : RampField I) (d : ℝ) (v x : I → ℝ) (a : ℝ) :
    r.shift d (-(a • v)) x =
    r.relative d v a x*exp (-(a*rowRead v x)-a^2*rowRead v v/2) := by
  have he : -(a*rowRead v x)-a^2*rowRead v v/2 =
      ∑ i, (-(a*v i*x i)-(a*v i)^2/2) := by
    rw [rowRead,rowRead,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,
      ← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he,relative,displacement,exp_sum,exp_sum,← Finset.prod_mul_distrib,shift]
  exact Finset.prod_congr rfl fun i _ => ramp_shift_factor (r.bound i) _ _ _

theorem projected_unit (B : J → I → ℝ) (ho : OrthoRows B) (i : I) :
    observeRows B (rowMix B (readColumn B i)) = readColumn B i := by
  funext j
  have h := leftover_orthogonal ho i j
  rw [leftoverRow,rowRead_sub,rowRead_unit,rowRead_symm (rowMix B _)] at h
  exact (sub_eq_zero.mp h).symm

omit [Fintype J] in
theorem observe_line (B : J → I → ℝ) (x v : I → ℝ) (a : ℝ) :
    observeRows B (x+a • v) = observeRows B x + a • observeRows B v := by
  ext j
  exact (rowRead_snd_add (B j) x _).trans (by rw [rowRead_snd_scale];rfl)

omit [Fintype J] in
theorem observe_unit (B : J → I → ℝ) (i : I) :
    observeRows B (unitRow i) = readColumn B i := by
  ext j
  exact (rowRead_symm (B j) (unitRow i)).trans (rowRead_unit i (B j))

end
end V8.RealModel
