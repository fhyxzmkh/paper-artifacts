import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data15104

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows15104_15136 : List CellEndpoint := screenExample100000Rows15104_15136

theorem screenA100000Block15104_15136 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15104 screenA100000Boundary15136 screenA100000Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15104_15136.quantiles
  · exact screenExample100000Block15104_15136.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15136_15168 : List CellEndpoint := screenExample100000Rows15136_15168

theorem screenA100000Block15136_15168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15136 screenA100000Boundary15168 screenA100000Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15136_15168.quantiles
  · exact screenExample100000Block15136_15168.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15168_15200 : List CellEndpoint := screenExample100000Rows15168_15200

theorem screenA100000Block15168_15200 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15168 screenA100000Boundary15200 screenA100000Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15168_15200.quantiles
  · exact screenExample100000Block15168_15200.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15200_15232 : List CellEndpoint := screenExample100000Rows15200_15232

theorem screenA100000Block15200_15232 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15200 screenA100000Boundary15232 screenA100000Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15200_15232.quantiles
  · exact screenExample100000Block15200_15232.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15232_15264 : List CellEndpoint := screenExample100000Rows15232_15264

theorem screenA100000Block15232_15264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15232 screenA100000Boundary15264 screenA100000Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15232_15264.quantiles
  · exact screenExample100000Block15232_15264.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15264_15296 : List CellEndpoint := screenExample100000Rows15264_15296

theorem screenA100000Block15264_15296 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15264 screenA100000Boundary15296 screenA100000Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15264_15296.quantiles
  · exact screenExample100000Block15264_15296.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15296_15328 : List CellEndpoint := screenExample100000Rows15296_15328

theorem screenA100000Block15296_15328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15296 screenA100000Boundary15328 screenA100000Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15296_15328.quantiles
  · exact screenExample100000Block15296_15328.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15328_15360 : List CellEndpoint := screenExample100000Rows15328_15360

theorem screenA100000Block15328_15360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15328 screenA100000Boundary15360 screenA100000Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15328_15360.quantiles
  · exact screenExample100000Block15328_15360.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15104_15168 : List CellEndpoint := screenA100000Rows15104_15136++screenA100000Rows15136_15168
theorem screenA100000Block15104_15168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15104 screenA100000Boundary15168 screenA100000Rows15104_15168 :=
  screenA100000Block15104_15136.append screenA100000Block15136_15168

def screenA100000Rows15168_15232 : List CellEndpoint := screenA100000Rows15168_15200++screenA100000Rows15200_15232
theorem screenA100000Block15168_15232 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15168 screenA100000Boundary15232 screenA100000Rows15168_15232 :=
  screenA100000Block15168_15200.append screenA100000Block15200_15232

def screenA100000Rows15104_15232 : List CellEndpoint := screenA100000Rows15104_15168++screenA100000Rows15168_15232
theorem screenA100000Block15104_15232 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15104 screenA100000Boundary15232 screenA100000Rows15104_15232 :=
  screenA100000Block15104_15168.append screenA100000Block15168_15232

def screenA100000Rows15232_15296 : List CellEndpoint := screenA100000Rows15232_15264++screenA100000Rows15264_15296
theorem screenA100000Block15232_15296 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15232 screenA100000Boundary15296 screenA100000Rows15232_15296 :=
  screenA100000Block15232_15264.append screenA100000Block15264_15296

def screenA100000Rows15296_15360 : List CellEndpoint := screenA100000Rows15296_15328++screenA100000Rows15328_15360
theorem screenA100000Block15296_15360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15296 screenA100000Boundary15360 screenA100000Rows15296_15360 :=
  screenA100000Block15296_15328.append screenA100000Block15328_15360

def screenA100000Rows15232_15360 : List CellEndpoint := screenA100000Rows15232_15296++screenA100000Rows15296_15360
theorem screenA100000Block15232_15360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15232 screenA100000Boundary15360 screenA100000Rows15232_15360 :=
  screenA100000Block15232_15296.append screenA100000Block15296_15360

def screenA100000Rows15104_15360 : List CellEndpoint := screenA100000Rows15104_15232++screenA100000Rows15232_15360
theorem screenA100000Block15104_15360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15104 screenA100000Boundary15360 screenA100000Rows15104_15360 :=
  screenA100000Block15104_15232.append screenA100000Block15232_15360

end V8.RealModel.ScreenGrid
