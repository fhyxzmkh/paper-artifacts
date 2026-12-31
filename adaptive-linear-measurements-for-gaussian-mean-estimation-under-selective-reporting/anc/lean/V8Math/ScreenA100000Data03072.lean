import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data03072

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows03072_03104 : List CellEndpoint := screenExample100000Rows03072_03104

theorem screenA100000Block03072_03104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03072 screenA100000Boundary03104 screenA100000Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03072_03104.quantiles
  · exact screenExample100000Block03072_03104.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03104_03136 : List CellEndpoint := screenExample100000Rows03104_03136

theorem screenA100000Block03104_03136 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03104 screenA100000Boundary03136 screenA100000Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03104_03136.quantiles
  · exact screenExample100000Block03104_03136.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03136_03168 : List CellEndpoint := screenExample100000Rows03136_03168

theorem screenA100000Block03136_03168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03136 screenA100000Boundary03168 screenA100000Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03136_03168.quantiles
  · exact screenExample100000Block03136_03168.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03168_03200 : List CellEndpoint := screenExample100000Rows03168_03200

theorem screenA100000Block03168_03200 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03168 screenA100000Boundary03200 screenA100000Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03168_03200.quantiles
  · exact screenExample100000Block03168_03200.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03200_03232 : List CellEndpoint := screenExample100000Rows03200_03232

theorem screenA100000Block03200_03232 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03200 screenA100000Boundary03232 screenA100000Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03200_03232.quantiles
  · exact screenExample100000Block03200_03232.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03232_03264 : List CellEndpoint := screenExample100000Rows03232_03264

theorem screenA100000Block03232_03264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03232 screenA100000Boundary03264 screenA100000Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03232_03264.quantiles
  · exact screenExample100000Block03232_03264.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03264_03296 : List CellEndpoint := screenExample100000Rows03264_03296

theorem screenA100000Block03264_03296 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03264 screenA100000Boundary03296 screenA100000Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03264_03296.quantiles
  · exact screenExample100000Block03264_03296.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03296_03328 : List CellEndpoint := screenExample100000Rows03296_03328

theorem screenA100000Block03296_03328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03296 screenA100000Boundary03328 screenA100000Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03296_03328.quantiles
  · exact screenExample100000Block03296_03328.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03072_03136 : List CellEndpoint := screenA100000Rows03072_03104++screenA100000Rows03104_03136
theorem screenA100000Block03072_03136 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03072 screenA100000Boundary03136 screenA100000Rows03072_03136 :=
  screenA100000Block03072_03104.append screenA100000Block03104_03136

def screenA100000Rows03136_03200 : List CellEndpoint := screenA100000Rows03136_03168++screenA100000Rows03168_03200
theorem screenA100000Block03136_03200 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03136 screenA100000Boundary03200 screenA100000Rows03136_03200 :=
  screenA100000Block03136_03168.append screenA100000Block03168_03200

def screenA100000Rows03072_03200 : List CellEndpoint := screenA100000Rows03072_03136++screenA100000Rows03136_03200
theorem screenA100000Block03072_03200 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03072 screenA100000Boundary03200 screenA100000Rows03072_03200 :=
  screenA100000Block03072_03136.append screenA100000Block03136_03200

def screenA100000Rows03200_03264 : List CellEndpoint := screenA100000Rows03200_03232++screenA100000Rows03232_03264
theorem screenA100000Block03200_03264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03200 screenA100000Boundary03264 screenA100000Rows03200_03264 :=
  screenA100000Block03200_03232.append screenA100000Block03232_03264

def screenA100000Rows03264_03328 : List CellEndpoint := screenA100000Rows03264_03296++screenA100000Rows03296_03328
theorem screenA100000Block03264_03328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03264 screenA100000Boundary03328 screenA100000Rows03264_03328 :=
  screenA100000Block03264_03296.append screenA100000Block03296_03328

def screenA100000Rows03200_03328 : List CellEndpoint := screenA100000Rows03200_03264++screenA100000Rows03264_03328
theorem screenA100000Block03200_03328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03200 screenA100000Boundary03328 screenA100000Rows03200_03328 :=
  screenA100000Block03200_03264.append screenA100000Block03264_03328

def screenA100000Rows03072_03328 : List CellEndpoint := screenA100000Rows03072_03200++screenA100000Rows03200_03328
theorem screenA100000Block03072_03328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03072 screenA100000Boundary03328 screenA100000Rows03072_03328 :=
  screenA100000Block03072_03200.append screenA100000Block03200_03328

end V8.RealModel.ScreenGrid
