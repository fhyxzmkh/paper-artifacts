import V8Math.GaussianBox

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

set_option maxRecDepth 5000

theorem gaussian_site15 : GaussianBox 1.5 0.1295175957 0.0668072013 := by
  have h := gaussianOK_sound 1.5 0.1295175957 0.0668072013 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_site17 : GaussianBox 1.7 0.0940490774 0.0445654628 := by
  have h := gaussianOK_sound 1.7 0.0940490774 0.0445654628 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_siteAL : GaussianBox 1.2443420336764 0.1839424979 0.1066868535 := by
  have h := gaussianOK_sound 1.2443420336764 0.1839424979 0.1066868535 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_siteAH : GaussianBox 1.2443420336766 0.1839424979 0.1066868535 := by
  have h := gaussianOK_sound 1.2443420336766 0.1839424979 0.1066868535 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_siteBL : GaussianBox 2.0739033894607 0.0464454781 0.0190441421 := by
  have h := gaussianOK_sound 2.0739033894607 0.0464454781 0.0190441421 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_siteBH : GaussianBox 2.0739033894610 0.0464454781 0.0190441421 := by
  have h := gaussianOK_sound 2.0739033894610 0.0464454781 0.0190441421 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_site225 : GaussianBox 2.25 0.0317396518 0.0122244727 := by
  have h := gaussianOK_sound 2.25 0.0317396518 0.0122244727 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_site325 : GaussianBox 3.25 0.0020290481 0.0005770250 := by
  have h := gaussianOK_sound 3.25 0.0020290481 0.0005770250 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_site350 : GaussianBox 3.50 0.0008726827 0.0002326291 := by
  have h := gaussianOK_sound 3.50 0.0008726827 0.0002326291 (by decide +kernel)
  push_cast at h
  exact h

theorem gaussian_site425 : GaussianBox 4.25 0.0000477186 0.0000106885 := by
  have h := gaussianOK_sound 4.25 0.0000477186 0.0000106885 (by decide +kernel)
  push_cast at h
  exact h

end
end V8.RealModel
