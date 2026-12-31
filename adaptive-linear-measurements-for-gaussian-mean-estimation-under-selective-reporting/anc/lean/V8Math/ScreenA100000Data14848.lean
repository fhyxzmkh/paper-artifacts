import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data14848

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows14848_14880 : List CellEndpoint := screenExample100000Rows14848_14880

theorem screenA100000Block14848_14880 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14848 screenA100000Boundary14880 screenA100000Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14848_14880.quantiles
  · exact screenExample100000Block14848_14880.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14880_14912 : List CellEndpoint := screenExample100000Rows14880_14912

theorem screenA100000Block14880_14912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14880 screenA100000Boundary14912 screenA100000Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14880_14912.quantiles
  · exact screenExample100000Block14880_14912.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14912_14944 : List CellEndpoint := screenExample100000Rows14912_14944

theorem screenA100000Block14912_14944 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14912 screenA100000Boundary14944 screenA100000Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14912_14944.quantiles
  · exact screenExample100000Block14912_14944.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14944_14976 : List CellEndpoint := screenExample100000Rows14944_14976

theorem screenA100000Block14944_14976 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14944 screenA100000Boundary14976 screenA100000Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14944_14976.quantiles
  · exact screenExample100000Block14944_14976.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14976_15008 : List CellEndpoint := screenExample100000Rows14976_15008

theorem screenA100000Block14976_15008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14976 screenA100000Boundary15008 screenA100000Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14976_15008.quantiles
  · exact screenExample100000Block14976_15008.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15008_15040 : List CellEndpoint := screenExample100000Rows15008_15040

theorem screenA100000Block15008_15040 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15008 screenA100000Boundary15040 screenA100000Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15008_15040.quantiles
  · exact screenExample100000Block15008_15040.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15040_15072 : List CellEndpoint := screenExample100000Rows15040_15072

theorem screenA100000Block15040_15072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15040 screenA100000Boundary15072 screenA100000Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15040_15072.quantiles
  · exact screenExample100000Block15040_15072.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15072_15104 : List CellEndpoint := screenExample100000Rows15072_15104

theorem screenA100000Block15072_15104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15072 screenA100000Boundary15104 screenA100000Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15072_15104.quantiles
  · exact screenExample100000Block15072_15104.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14848_14912 : List CellEndpoint := screenA100000Rows14848_14880++screenA100000Rows14880_14912
theorem screenA100000Block14848_14912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14848 screenA100000Boundary14912 screenA100000Rows14848_14912 :=
  screenA100000Block14848_14880.append screenA100000Block14880_14912

def screenA100000Rows14912_14976 : List CellEndpoint := screenA100000Rows14912_14944++screenA100000Rows14944_14976
theorem screenA100000Block14912_14976 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14912 screenA100000Boundary14976 screenA100000Rows14912_14976 :=
  screenA100000Block14912_14944.append screenA100000Block14944_14976

def screenA100000Rows14848_14976 : List CellEndpoint := screenA100000Rows14848_14912++screenA100000Rows14912_14976
theorem screenA100000Block14848_14976 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14848 screenA100000Boundary14976 screenA100000Rows14848_14976 :=
  screenA100000Block14848_14912.append screenA100000Block14912_14976

def screenA100000Rows14976_15040 : List CellEndpoint := screenA100000Rows14976_15008++screenA100000Rows15008_15040
theorem screenA100000Block14976_15040 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14976 screenA100000Boundary15040 screenA100000Rows14976_15040 :=
  screenA100000Block14976_15008.append screenA100000Block15008_15040

def screenA100000Rows15040_15104 : List CellEndpoint := screenA100000Rows15040_15072++screenA100000Rows15072_15104
theorem screenA100000Block15040_15104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15040 screenA100000Boundary15104 screenA100000Rows15040_15104 :=
  screenA100000Block15040_15072.append screenA100000Block15072_15104

def screenA100000Rows14976_15104 : List CellEndpoint := screenA100000Rows14976_15040++screenA100000Rows15040_15104
theorem screenA100000Block14976_15104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14976 screenA100000Boundary15104 screenA100000Rows14976_15104 :=
  screenA100000Block14976_15040.append screenA100000Block15040_15104

def screenA100000Rows14848_15104 : List CellEndpoint := screenA100000Rows14848_14976++screenA100000Rows14976_15104
theorem screenA100000Block14848_15104 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14848 screenA100000Boundary15104 screenA100000Rows14848_15104 :=
  screenA100000Block14848_14976.append screenA100000Block14976_15104

end V8.RealModel.ScreenGrid
