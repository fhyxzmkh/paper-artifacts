import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA130300 : FixedRowCertificate 162875 15312 20787 ∧ FixedRowCertificate 130300 15511 21336 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA125000 : FixedRowCertificate 156250 15353 20887 ∧ FixedRowCertificate 125000 15552 21441 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA121100 : FixedRowCertificate 151375 15384 20965 ∧ FixedRowCertificate 121100 15583 21521 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA118500 : FixedRowCertificate 148125 15405 21018 ∧ FixedRowCertificate 118500 15605 21577 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA20Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 20).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA130300
  · exact fixedBandRowA125000
  · exact fixedBandRowA121100
  · exact fixedBandRowA118500

end V8.RealModel.QuadCheck
