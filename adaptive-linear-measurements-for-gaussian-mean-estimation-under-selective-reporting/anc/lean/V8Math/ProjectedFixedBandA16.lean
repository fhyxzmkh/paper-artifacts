import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA156000 : FixedRowCertificate 195000 15139 20363 ∧ FixedRowCertificate 156000 15335 20891 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA148300 : FixedRowCertificate 185375 15187 20481 ∧ FixedRowCertificate 148300 15384 21014 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA142000 : FixedRowCertificate 177500 15229 20583 ∧ FixedRowCertificate 142000 15426 21121 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA135500 : FixedRowCertificate 169375 15274 20694 ∧ FixedRowCertificate 135500 15472 21237 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA16Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 16).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA156000
  · exact fixedBandRowA148300
  · exact fixedBandRowA142000
  · exact fixedBandRowA135500

end V8.RealModel.QuadCheck
