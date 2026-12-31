import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data11264

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows11264_11296 : List CellEndpoint := screenExample100000Rows11264_11296

theorem screenA100000Block11264_11296 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11264 screenA100000Boundary11296 screenA100000Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11264_11296.quantiles
  · exact screenExample100000Block11264_11296.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11296_11328 : List CellEndpoint := screenExample100000Rows11296_11328

theorem screenA100000Block11296_11328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11296 screenA100000Boundary11328 screenA100000Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11296_11328.quantiles
  · exact screenExample100000Block11296_11328.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11328_11360 : List CellEndpoint := screenExample100000Rows11328_11360

theorem screenA100000Block11328_11360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11328 screenA100000Boundary11360 screenA100000Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11328_11360.quantiles
  · exact screenExample100000Block11328_11360.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11360_11392 : List CellEndpoint := screenExample100000Rows11360_11392

theorem screenA100000Block11360_11392 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11360 screenA100000Boundary11392 screenA100000Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11360_11392.quantiles
  · exact screenExample100000Block11360_11392.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11392_11424 : List CellEndpoint := screenExample100000Rows11392_11424

theorem screenA100000Block11392_11424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11392 screenA100000Boundary11424 screenA100000Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11392_11424.quantiles
  · exact screenExample100000Block11392_11424.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11424_11456 : List CellEndpoint := screenExample100000Rows11424_11456

theorem screenA100000Block11424_11456 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11424 screenA100000Boundary11456 screenA100000Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11424_11456.quantiles
  · exact screenExample100000Block11424_11456.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11456_11488 : List CellEndpoint := screenExample100000Rows11456_11488

theorem screenA100000Block11456_11488 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11456 screenA100000Boundary11488 screenA100000Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11456_11488.quantiles
  · exact screenExample100000Block11456_11488.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11488_11520 : List CellEndpoint := screenExample100000Rows11488_11520

theorem screenA100000Block11488_11520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11488 screenA100000Boundary11520 screenA100000Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11488_11520.quantiles
  · exact screenExample100000Block11488_11520.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11264_11328 : List CellEndpoint := screenA100000Rows11264_11296++screenA100000Rows11296_11328
theorem screenA100000Block11264_11328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11264 screenA100000Boundary11328 screenA100000Rows11264_11328 :=
  screenA100000Block11264_11296.append screenA100000Block11296_11328

def screenA100000Rows11328_11392 : List CellEndpoint := screenA100000Rows11328_11360++screenA100000Rows11360_11392
theorem screenA100000Block11328_11392 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11328 screenA100000Boundary11392 screenA100000Rows11328_11392 :=
  screenA100000Block11328_11360.append screenA100000Block11360_11392

def screenA100000Rows11264_11392 : List CellEndpoint := screenA100000Rows11264_11328++screenA100000Rows11328_11392
theorem screenA100000Block11264_11392 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11264 screenA100000Boundary11392 screenA100000Rows11264_11392 :=
  screenA100000Block11264_11328.append screenA100000Block11328_11392

def screenA100000Rows11392_11456 : List CellEndpoint := screenA100000Rows11392_11424++screenA100000Rows11424_11456
theorem screenA100000Block11392_11456 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11392 screenA100000Boundary11456 screenA100000Rows11392_11456 :=
  screenA100000Block11392_11424.append screenA100000Block11424_11456

def screenA100000Rows11456_11520 : List CellEndpoint := screenA100000Rows11456_11488++screenA100000Rows11488_11520
theorem screenA100000Block11456_11520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11456 screenA100000Boundary11520 screenA100000Rows11456_11520 :=
  screenA100000Block11456_11488.append screenA100000Block11488_11520

def screenA100000Rows11392_11520 : List CellEndpoint := screenA100000Rows11392_11456++screenA100000Rows11456_11520
theorem screenA100000Block11392_11520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11392 screenA100000Boundary11520 screenA100000Rows11392_11520 :=
  screenA100000Block11392_11456.append screenA100000Block11456_11520

def screenA100000Rows11264_11520 : List CellEndpoint := screenA100000Rows11264_11392++screenA100000Rows11392_11520
theorem screenA100000Block11264_11520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11264 screenA100000Boundary11520 screenA100000Rows11264_11520 :=
  screenA100000Block11264_11392.append screenA100000Block11392_11520

end V8.RealModel.ScreenGrid
