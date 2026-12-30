import Paper.ApproxFeasibleWitnesses

set_option autoImplicit false

namespace Paper

/-- The appendix gives the upper endpoint in units of 0.001 × 10⁻³. -/
def Table2ApproxInversionRounded (n T : ℕ) (ε g upper : ℝ) : Prop :=
  ∃ hg : 0 ≤ g ∧ g ≤ 1,
    let q := productMask (T := T) (fun _ => g) (fun _ => hg)
    ApproxLDP q.channel ε (1/10^10) ∧ Calibrated q.channel (fun _ => g) ∧
      D q.channel n = 0 ∧ Dfb q n = 0 ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain n g)) ∈
        Set.Ioc (upper - 1/10^6) upper

private theorem table2ApproxInversionRounded_of_certificate {n T : ℕ} {ε g upper : ℝ}
    (h : Table2ApproxProductCertificate n T ε g)
    (hr : (1/g^2-1)/(4*(n : ℝ)) ∈ Set.Ioc (upper - 1/10^6) upper) :
    Table2ApproxInversionRounded n T ε g upper := by
  obtain ⟨hg, hPriv, hCal, hD, hFb, hLoss⟩ := h
  refine ⟨hg, hPriv, hCal, hD, hFb, ?_⟩
  rw [hLoss]
  exact hr

theorem table2ApproxInversionRounded_256_4_65536 :
    Table2ApproxInversionRounded 65536 256 4 (2760798668/137438953472) (9451/10^6) :=
  table2ApproxInversionRounded_of_certificate table2ApproxProduct_256_4_65536
    (by norm_num [Set.mem_Ioc])

theorem table2ApproxInversionRounded_512_4_262144 :
    Table2ApproxInversionRounded 262144 512 4 (1940174664/137438953472) (4785/10^6) :=
  table2ApproxInversionRounded_of_certificate table2ApproxProduct_512_4_262144
    (by norm_num [Set.mem_Ioc])

theorem table2ApproxInversionRounded_1024_4_1048576 :
    Table2ApproxInversionRounded 1048576 1024 4 (1367276415/137438953472) (2409/10^6) :=
  table2ApproxInversionRounded_of_certificate table2ApproxProduct_1024_4_1048576
    (by norm_num [Set.mem_Ioc])

theorem table2ApproxInversionRounded_256_1_1048576 :
    Table2ApproxInversionRounded 1048576 256 1 (739705029/137438953472) (8231/10^6) :=
  table2ApproxInversionRounded_of_certificate table2ApproxProduct_256_1_1048576
    (by norm_num [Set.mem_Ioc])

theorem table2ApproxInversionRounded_256_2_1048576 :
    Table2ApproxInversionRounded 1048576 256 2 (1436413123/137438953472) (2183/10^6) :=
  table2ApproxInversionRounded_of_certificate table2ApproxProduct_256_2_1048576
    (by norm_num [Set.mem_Ioc])

theorem table2ApproxInversionRounded_256_4_1048576 :
    Table2ApproxInversionRounded 1048576 256 4 (2760798668/137438953472) (591/10^6) :=
  table2ApproxInversionRounded_of_certificate table2ApproxProduct_256_4_1048576
    (by norm_num [Set.mem_Ioc])

end Paper
