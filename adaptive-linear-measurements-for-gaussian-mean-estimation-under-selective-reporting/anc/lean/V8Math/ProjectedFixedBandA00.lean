import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA606900 : FixedRowCertificate 758625 13982 17613 ∧ FixedRowCertificate 606900 14163 18016 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA537900 : FixedRowCertificate 672375 14076 17829 ∧ FixedRowCertificate 537900 14258 18242 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA482200 : FixedRowCertificate 602750 14162 18029 ∧ FixedRowCertificate 482200 14346 18450 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA433200 : FixedRowCertificate 541500 14247 18229 ∧ FixedRowCertificate 433200 14432 18659 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA00Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 0).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA606900
  · exact fixedBandRowA537900
  · exact fixedBandRowA482200
  · exact fixedBandRowA433200

end V8.RealModel.QuadCheck
