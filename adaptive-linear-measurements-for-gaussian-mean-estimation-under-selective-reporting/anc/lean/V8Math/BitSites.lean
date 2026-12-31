import V8Math.WideGaussian

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit
set_option maxRecDepth 5000

theorem site2 : Wide.GaussianBox 2 0.0539909665132 0.0227501319482 := by
  have h := Wide.gaussianOK_sound 2 0.0539909665132 0.0227501319482 (by decide +kernel)
  push_cast at h
  exact h

theorem site159 : Wide.GaussianBox 1.59 0.1127042065758 0.0559174025195 := by
  have h := Wide.gaussianOK_sound 1.59 0.1127042065758 0.0559174025195 (by decide +kernel)
  push_cast at h
  exact h

theorem site24745 : Wide.GaussianBox 2.4745 0.0186760437704 0.0066711410391 := by
  have h := Wide.gaussianOK_sound 2.4745 0.0186760437704 0.0066711410391 (by decide +kernel)
  push_cast at h
  exact h

theorem site28846 : Wide.GaussianBox 2.8846 0.0062236600476 0.0019595563374 := by
  have h := Wide.gaussianOK_sound 2.8846 0.0062236600476 0.0019595563374 (by decide +kernel)
  push_cast at h
  exact h

theorem site3 : Wide.GaussianBox 3 0.0044318484119 0.0013498980316 := by
  have h := Wide.gaussianOK_sound 3 0.0044318484119 0.0013498980316 (by decide +kernel)
  push_cast at h
  exact h

theorem site278 : Wide.GaussianBox 2.78 0.0083696891547 0.0027179449227 := by
  have h := Wide.gaussianOK_sound 2.78 0.0083696891547 0.0027179449227 (by decide +kernel)
  push_cast at h
  exact h

theorem site3119 : Wide.GaussianBox 3.119 0.0030794045358 0.0009073298065 := by
  have h := Wide.gaussianOK_sound 3.119 0.0030794045358 0.0009073298065 (by decide +kernel)
  push_cast at h
  exact h

theorem site437 : Wide.GaussianBox 4.37 0.0000284492564 0.0000062123268 := by
  have h := Wide.gaussianOK_sound 4.37 0.0000284492564 0.0000062123268 (by decide +kernel)
  push_cast at h
  exact h

theorem site478 : Wide.GaussianBox 4.78 0.0000043595639 0.0000008764760 := by
  have h := Wide.gaussianOK_sound 4.78 0.0000043595639 0.0000008764760 (by decide +kernel)
  push_cast at h
  exact h

theorem lower_site_gap : Q 2.4745/2 - 1.5*Q 2.8846 < 0.000397 := by
  linarith [site24745.2.2.2,site28846.2.2.1]

theorem upper_site_gap : Q 3/2 < 0.001 := by linarith [site3.2.2.2]

theorem upper_site_change : Q 2.78 < 3*Q 3.119 := by
  linarith [site278.2.2.2,site3119.2.2.1]

theorem coarse_mass : 0.022 < Q 2 ∧ Q 1.59 < 2.5*Q 2 := by
  constructor <;> linarith [site2.2.2.1,site159.2.2.2]

theorem ratio_site : 2*(1.5*Q 4.78) < Q 4.37/2 := by
  linarith [site437.2.2.1,site478.2.2.2]

theorem root_site : √(1000000*(Q 4.37/2))-√(1000000*(1.5*Q 4.78)) < 0.6159 := by
  have ha : √(1000000*(Q 4.37/2)) ≤ 1.76245 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith [site437.2.2.2]
  have hb : 1.14656 ≤ √(1000000*(1.5*Q 4.78)) := by
    apply Real.le_sqrt_of_sq_le
    linarith [site478.2.2.1]
  linarith

end PrivateBit

end
end V8.RealModel
