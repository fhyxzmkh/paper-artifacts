import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data11008

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows11008_11040 : List CellEndpoint := screenExample100000Rows11008_11040

theorem screenA100000Block11008_11040 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11008 screenA100000Boundary11040 screenA100000Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11008_11040.quantiles
  · exact screenExample100000Block11008_11040.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11040_11072 : List CellEndpoint := screenExample100000Rows11040_11072

theorem screenA100000Block11040_11072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11040 screenA100000Boundary11072 screenA100000Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11040_11072.quantiles
  · exact screenExample100000Block11040_11072.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11072_11104 : List CellEndpoint := screenExample100000Rows11072_11104

theorem screenA100000Block11072_11104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11072 screenA100000Boundary11104 screenA100000Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11072_11104.quantiles
  · exact screenExample100000Block11072_11104.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11104_11136 : List CellEndpoint := screenExample100000Rows11104_11136

theorem screenA100000Block11104_11136 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11104 screenA100000Boundary11136 screenA100000Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11104_11136.quantiles
  · exact screenExample100000Block11104_11136.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11136_11168 : List CellEndpoint := screenExample100000Rows11136_11168

theorem screenA100000Block11136_11168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11136 screenA100000Boundary11168 screenA100000Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11136_11168.quantiles
  · exact screenExample100000Block11136_11168.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11168_11200 : List CellEndpoint := screenExample100000Rows11168_11200

theorem screenA100000Block11168_11200 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11168 screenA100000Boundary11200 screenA100000Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11168_11200.quantiles
  · exact screenExample100000Block11168_11200.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11200_11232 : List CellEndpoint := screenExample100000Rows11200_11232

theorem screenA100000Block11200_11232 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11200 screenA100000Boundary11232 screenA100000Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11200_11232.quantiles
  · exact screenExample100000Block11200_11232.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11232_11264 : List CellEndpoint := screenExample100000Rows11232_11264

theorem screenA100000Block11232_11264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11232 screenA100000Boundary11264 screenA100000Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11232_11264.quantiles
  · exact screenExample100000Block11232_11264.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11008_11072 : List CellEndpoint := screenA100000Rows11008_11040++screenA100000Rows11040_11072
theorem screenA100000Block11008_11072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11008 screenA100000Boundary11072 screenA100000Rows11008_11072 :=
  screenA100000Block11008_11040.append screenA100000Block11040_11072

def screenA100000Rows11072_11136 : List CellEndpoint := screenA100000Rows11072_11104++screenA100000Rows11104_11136
theorem screenA100000Block11072_11136 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11072 screenA100000Boundary11136 screenA100000Rows11072_11136 :=
  screenA100000Block11072_11104.append screenA100000Block11104_11136

def screenA100000Rows11008_11136 : List CellEndpoint := screenA100000Rows11008_11072++screenA100000Rows11072_11136
theorem screenA100000Block11008_11136 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11008 screenA100000Boundary11136 screenA100000Rows11008_11136 :=
  screenA100000Block11008_11072.append screenA100000Block11072_11136

def screenA100000Rows11136_11200 : List CellEndpoint := screenA100000Rows11136_11168++screenA100000Rows11168_11200
theorem screenA100000Block11136_11200 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11136 screenA100000Boundary11200 screenA100000Rows11136_11200 :=
  screenA100000Block11136_11168.append screenA100000Block11168_11200

def screenA100000Rows11200_11264 : List CellEndpoint := screenA100000Rows11200_11232++screenA100000Rows11232_11264
theorem screenA100000Block11200_11264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11200 screenA100000Boundary11264 screenA100000Rows11200_11264 :=
  screenA100000Block11200_11232.append screenA100000Block11232_11264

def screenA100000Rows11136_11264 : List CellEndpoint := screenA100000Rows11136_11200++screenA100000Rows11200_11264
theorem screenA100000Block11136_11264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11136 screenA100000Boundary11264 screenA100000Rows11136_11264 :=
  screenA100000Block11136_11200.append screenA100000Block11200_11264

def screenA100000Rows11008_11264 : List CellEndpoint := screenA100000Rows11008_11136++screenA100000Rows11136_11264
theorem screenA100000Block11008_11264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11008 screenA100000Boundary11264 screenA100000Rows11008_11264 :=
  screenA100000Block11008_11136.append screenA100000Block11136_11264

end V8.RealModel.ScreenGrid
