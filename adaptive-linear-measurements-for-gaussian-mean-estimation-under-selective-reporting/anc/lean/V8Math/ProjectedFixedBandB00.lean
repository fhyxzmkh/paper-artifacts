import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowB606900 : FixedRowCertificate 867000 13881 17380 :=
  by decide +kernel

private theorem fixedBandRowB599700 : FixedRowCertificate 856715 13890 17401 :=
  by decide +kernel

private theorem fixedBandRowB592400 : FixedRowCertificate 846286 13899 17422 :=
  by decide +kernel

private theorem fixedBandRowB585100 : FixedRowCertificate 835858 13908 17443 :=
  by decide +kernel

theorem fixedBandPanelB00Checks {r : BandTableRow} (hr : r ∈ ((bandPanelB.drop 0).take 4)) :
    FixedBandExpandedCertificate 10 7 r := by
  simp only [bandPanelB,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowB606900
  · exact fixedBandRowB599700
  · exact fixedBandRowB592400
  · exact fixedBandRowB585100

end V8.RealModel.QuadCheck
