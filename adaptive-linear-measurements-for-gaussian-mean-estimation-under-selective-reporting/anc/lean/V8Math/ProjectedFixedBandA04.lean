import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA387000 : FixedRowCertificate 483750 14339 18444 ∧ FixedRowCertificate 387000 14525 18884 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA353500 : FixedRowCertificate 441875 14414 18620 ∧ FixedRowCertificate 353500 14601 19068 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA322300 : FixedRowCertificate 402875 14491 18803 ∧ FixedRowCertificate 322300 14679 19259 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA294200 : FixedRowCertificate 367750 14569 18987 ∧ FixedRowCertificate 294200 14758 19451 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA04Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 4).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA387000
  · exact fixedBandRowA353500
  · exact fixedBandRowA322300
  · exact fixedBandRowA294200

theorem fixedRiskEqual353500 {N : ℕ} (hN : 353500 ≤ N) :
    (19068:ℝ)/1000000 < fixedMinimax N 353500 (1/2) :=
  fixedBandRowA353500.2.lower hN

end V8.RealModel.QuadCheck
