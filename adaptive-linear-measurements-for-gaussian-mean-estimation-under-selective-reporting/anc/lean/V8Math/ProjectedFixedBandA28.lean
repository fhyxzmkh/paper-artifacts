import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA104000 : FixedRowCertificate 130000 15536 21342 ∧ FixedRowCertificate 104000 15737 21917 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA102700 : FixedRowCertificate 128375 15549 21374 ∧ FixedRowCertificate 102700 15751 21951 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA101300 : FixedRowCertificate 126625 15563 21408 ∧ FixedRowCertificate 101300 15765 21987 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA100000 : FixedRowCertificate 125000 15576 21441 ∧ FixedRowCertificate 100000 15778 22021 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA28Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 28).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA104000
  · exact fixedBandRowA102700
  · exact fixedBandRowA101300
  · exact fixedBandRowA100000

end V8.RealModel.QuadCheck
