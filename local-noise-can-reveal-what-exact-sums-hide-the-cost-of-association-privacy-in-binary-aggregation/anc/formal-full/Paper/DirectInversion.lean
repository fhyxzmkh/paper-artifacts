import Paper.Table2IntegerVerification
import Paper.ScalarRisk.Variance

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem invertGain_worstLoss_uniform [Nonempty (Fin T)] (Q : Channel T) (hn : 0 < n)
    {μ : ℝ} (hμ : μ ≠ 0) (hcal : Calibrated Q (fun _ => μ)) :
    worstLoss Q (coordinateAsJoint (fun _ => ScalarRisk.invertGain n μ)) =
      (1-μ^2)/(4*(n : ℝ)*μ^2) := by
  have h (t : Fin T) (x : Matrix n T) :
      loss Q x t (coordinateAsJoint (fun _ => ScalarRisk.invertGain n μ) t) =
        (1-μ^2)/(4*(n : ℝ)*μ^2) :=
    (ScalarRisk.column_loss_eq_scalar hcal x t (ScalarRisk.invertGain n μ)).trans
      (ScalarRisk.invertGain_squaredError hn hμ (counts x t))
  unfold worstLoss
  simp only [h, ciSup_const]

end Paper
