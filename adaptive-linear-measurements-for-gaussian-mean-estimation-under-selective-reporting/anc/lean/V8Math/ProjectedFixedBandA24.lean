import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA114500 : FixedRowCertificate 143125 15440 21102 ∧ FixedRowCertificate 114500 15640 21666 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA111900 : FixedRowCertificate 139875 15462 21159 ∧ FixedRowCertificate 111900 15663 21725 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA109300 : FixedRowCertificate 136625 15486 21217 ∧ FixedRowCertificate 109300 15687 21786 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA106600 : FixedRowCertificate 133250 15511 21280 ∧ FixedRowCertificate 106600 15712 21852 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA24Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 24).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA114500
  · exact fixedBandRowA111900
  · exact fixedBandRowA109300
  · exact fixedBandRowA106600

end V8.RealModel.QuadCheck
