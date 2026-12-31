import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data02304

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows02304_02336 : List CellEndpoint := screenExample100000Rows02304_02336

theorem screenA100000Block02304_02336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02304 screenA100000Boundary02336 screenA100000Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02304_02336.quantiles
  · exact screenExample100000Block02304_02336.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02336_02368 : List CellEndpoint := screenExample100000Rows02336_02368

theorem screenA100000Block02336_02368 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02336 screenA100000Boundary02368 screenA100000Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02336_02368.quantiles
  · exact screenExample100000Block02336_02368.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02368_02400 : List CellEndpoint := screenExample100000Rows02368_02400

theorem screenA100000Block02368_02400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02368 screenA100000Boundary02400 screenA100000Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02368_02400.quantiles
  · exact screenExample100000Block02368_02400.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02400_02432 : List CellEndpoint := screenExample100000Rows02400_02432

theorem screenA100000Block02400_02432 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02400 screenA100000Boundary02432 screenA100000Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02400_02432.quantiles
  · exact screenExample100000Block02400_02432.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02432_02464 : List CellEndpoint := screenExample100000Rows02432_02464

theorem screenA100000Block02432_02464 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02432 screenA100000Boundary02464 screenA100000Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02432_02464.quantiles
  · exact screenExample100000Block02432_02464.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02464_02496 : List CellEndpoint := screenExample100000Rows02464_02496

theorem screenA100000Block02464_02496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02464 screenA100000Boundary02496 screenA100000Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02464_02496.quantiles
  · exact screenExample100000Block02464_02496.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02496_02528 : List CellEndpoint := screenExample100000Rows02496_02528

theorem screenA100000Block02496_02528 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02496 screenA100000Boundary02528 screenA100000Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02496_02528.quantiles
  · exact screenExample100000Block02496_02528.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02528_02560 : List CellEndpoint := screenExample100000Rows02528_02560

theorem screenA100000Block02528_02560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02528 screenA100000Boundary02560 screenA100000Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02528_02560.quantiles
  · exact screenExample100000Block02528_02560.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02304_02368 : List CellEndpoint := screenA100000Rows02304_02336++screenA100000Rows02336_02368
theorem screenA100000Block02304_02368 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02304 screenA100000Boundary02368 screenA100000Rows02304_02368 :=
  screenA100000Block02304_02336.append screenA100000Block02336_02368

def screenA100000Rows02368_02432 : List CellEndpoint := screenA100000Rows02368_02400++screenA100000Rows02400_02432
theorem screenA100000Block02368_02432 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02368 screenA100000Boundary02432 screenA100000Rows02368_02432 :=
  screenA100000Block02368_02400.append screenA100000Block02400_02432

def screenA100000Rows02304_02432 : List CellEndpoint := screenA100000Rows02304_02368++screenA100000Rows02368_02432
theorem screenA100000Block02304_02432 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02304 screenA100000Boundary02432 screenA100000Rows02304_02432 :=
  screenA100000Block02304_02368.append screenA100000Block02368_02432

def screenA100000Rows02432_02496 : List CellEndpoint := screenA100000Rows02432_02464++screenA100000Rows02464_02496
theorem screenA100000Block02432_02496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02432 screenA100000Boundary02496 screenA100000Rows02432_02496 :=
  screenA100000Block02432_02464.append screenA100000Block02464_02496

def screenA100000Rows02496_02560 : List CellEndpoint := screenA100000Rows02496_02528++screenA100000Rows02528_02560
theorem screenA100000Block02496_02560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02496 screenA100000Boundary02560 screenA100000Rows02496_02560 :=
  screenA100000Block02496_02528.append screenA100000Block02528_02560

def screenA100000Rows02432_02560 : List CellEndpoint := screenA100000Rows02432_02496++screenA100000Rows02496_02560
theorem screenA100000Block02432_02560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02432 screenA100000Boundary02560 screenA100000Rows02432_02560 :=
  screenA100000Block02432_02496.append screenA100000Block02496_02560

def screenA100000Rows02304_02560 : List CellEndpoint := screenA100000Rows02304_02432++screenA100000Rows02432_02560
theorem screenA100000Block02304_02560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02304 screenA100000Boundary02560 screenA100000Rows02304_02560 :=
  screenA100000Block02304_02432.append screenA100000Block02432_02560

end V8.RealModel.ScreenGrid
