import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data06912

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows06912_06944 : List CellEndpoint := screenExample100000Rows06912_06944

theorem screenA100000Block06912_06944 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06912 screenA100000Boundary06944 screenA100000Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06912_06944.quantiles
  · exact screenExample100000Block06912_06944.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06944_06976 : List CellEndpoint := screenExample100000Rows06944_06976

theorem screenA100000Block06944_06976 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06944 screenA100000Boundary06976 screenA100000Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06944_06976.quantiles
  · exact screenExample100000Block06944_06976.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06976_07008 : List CellEndpoint := screenExample100000Rows06976_07008

theorem screenA100000Block06976_07008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06976 screenA100000Boundary07008 screenA100000Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06976_07008.quantiles
  · exact screenExample100000Block06976_07008.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07008_07040 : List CellEndpoint := screenExample100000Rows07008_07040

theorem screenA100000Block07008_07040 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07008 screenA100000Boundary07040 screenA100000Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07008_07040.quantiles
  · exact screenExample100000Block07008_07040.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07040_07072 : List CellEndpoint := screenExample100000Rows07040_07072

theorem screenA100000Block07040_07072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07040 screenA100000Boundary07072 screenA100000Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07040_07072.quantiles
  · exact screenExample100000Block07040_07072.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07072_07104 : List CellEndpoint := screenExample100000Rows07072_07104

theorem screenA100000Block07072_07104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07072 screenA100000Boundary07104 screenA100000Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07072_07104.quantiles
  · exact screenExample100000Block07072_07104.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07104_07136 : List CellEndpoint := screenExample100000Rows07104_07136

theorem screenA100000Block07104_07136 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07104 screenA100000Boundary07136 screenA100000Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07104_07136.quantiles
  · exact screenExample100000Block07104_07136.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07136_07168 : List CellEndpoint := screenExample100000Rows07136_07168

theorem screenA100000Block07136_07168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07136 screenA100000Boundary07168 screenA100000Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07136_07168.quantiles
  · exact screenExample100000Block07136_07168.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06912_06976 : List CellEndpoint := screenA100000Rows06912_06944++screenA100000Rows06944_06976
theorem screenA100000Block06912_06976 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06912 screenA100000Boundary06976 screenA100000Rows06912_06976 :=
  screenA100000Block06912_06944.append screenA100000Block06944_06976

def screenA100000Rows06976_07040 : List CellEndpoint := screenA100000Rows06976_07008++screenA100000Rows07008_07040
theorem screenA100000Block06976_07040 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06976 screenA100000Boundary07040 screenA100000Rows06976_07040 :=
  screenA100000Block06976_07008.append screenA100000Block07008_07040

def screenA100000Rows06912_07040 : List CellEndpoint := screenA100000Rows06912_06976++screenA100000Rows06976_07040
theorem screenA100000Block06912_07040 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06912 screenA100000Boundary07040 screenA100000Rows06912_07040 :=
  screenA100000Block06912_06976.append screenA100000Block06976_07040

def screenA100000Rows07040_07104 : List CellEndpoint := screenA100000Rows07040_07072++screenA100000Rows07072_07104
theorem screenA100000Block07040_07104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07040 screenA100000Boundary07104 screenA100000Rows07040_07104 :=
  screenA100000Block07040_07072.append screenA100000Block07072_07104

def screenA100000Rows07104_07168 : List CellEndpoint := screenA100000Rows07104_07136++screenA100000Rows07136_07168
theorem screenA100000Block07104_07168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07104 screenA100000Boundary07168 screenA100000Rows07104_07168 :=
  screenA100000Block07104_07136.append screenA100000Block07136_07168

def screenA100000Rows07040_07168 : List CellEndpoint := screenA100000Rows07040_07104++screenA100000Rows07104_07168
theorem screenA100000Block07040_07168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07040 screenA100000Boundary07168 screenA100000Rows07040_07168 :=
  screenA100000Block07040_07104.append screenA100000Block07104_07168

def screenA100000Rows06912_07168 : List CellEndpoint := screenA100000Rows06912_07040++screenA100000Rows07040_07168
theorem screenA100000Block06912_07168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06912 screenA100000Boundary07168 screenA100000Rows06912_07168 :=
  screenA100000Block06912_07040.append screenA100000Block07040_07168

end V8.RealModel.ScreenGrid
