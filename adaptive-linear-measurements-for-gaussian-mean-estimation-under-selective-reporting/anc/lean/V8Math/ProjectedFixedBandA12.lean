import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA198400 : FixedRowCertificate 248000 14916 19821 ∧ FixedRowCertificate 198400 15109 20323 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA185700 : FixedRowCertificate 232125 14977 19967 ∧ FixedRowCertificate 185700 15171 20476 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA175400 : FixedRowCertificate 219250 15030 20095 ∧ FixedRowCertificate 175400 15225 20610 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA165100 : FixedRowCertificate 206375 15086 20233 ∧ FixedRowCertificate 165100 15282 20754 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA12Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 12).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA198400
  · exact fixedBandRowA185700
  · exact fixedBandRowA175400
  · exact fixedBandRowA165100

end V8.RealModel.QuadCheck
