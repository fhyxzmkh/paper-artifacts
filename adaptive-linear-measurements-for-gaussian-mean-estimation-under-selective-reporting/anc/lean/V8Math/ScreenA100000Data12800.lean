import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data12800

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows12800_12832 : List CellEndpoint := screenExample100000Rows12800_12832

theorem screenA100000Block12800_12832 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12800 screenA100000Boundary12832 screenA100000Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12800_12832.quantiles
  · exact screenExample100000Block12800_12832.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12832_12864 : List CellEndpoint := screenExample100000Rows12832_12864

theorem screenA100000Block12832_12864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12832 screenA100000Boundary12864 screenA100000Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12832_12864.quantiles
  · exact screenExample100000Block12832_12864.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12864_12896 : List CellEndpoint := screenExample100000Rows12864_12896

theorem screenA100000Block12864_12896 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12864 screenA100000Boundary12896 screenA100000Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12864_12896.quantiles
  · exact screenExample100000Block12864_12896.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12896_12928 : List CellEndpoint := screenExample100000Rows12896_12928

theorem screenA100000Block12896_12928 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12896 screenA100000Boundary12928 screenA100000Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12896_12928.quantiles
  · exact screenExample100000Block12896_12928.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12928_12960 : List CellEndpoint := screenExample100000Rows12928_12960

theorem screenA100000Block12928_12960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12928 screenA100000Boundary12960 screenA100000Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12928_12960.quantiles
  · exact screenExample100000Block12928_12960.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12960_12992 : List CellEndpoint := screenExample100000Rows12960_12992

theorem screenA100000Block12960_12992 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12960 screenA100000Boundary12992 screenA100000Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12960_12992.quantiles
  · exact screenExample100000Block12960_12992.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12992_13024 : List CellEndpoint := screenExample100000Rows12992_13024

theorem screenA100000Block12992_13024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12992 screenA100000Boundary13024 screenA100000Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12992_13024.quantiles
  · exact screenExample100000Block12992_13024.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13024_13056 : List CellEndpoint := screenExample100000Rows13024_13056

theorem screenA100000Block13024_13056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13024 screenA100000Boundary13056 screenA100000Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13024_13056.quantiles
  · exact screenExample100000Block13024_13056.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12800_12864 : List CellEndpoint := screenA100000Rows12800_12832++screenA100000Rows12832_12864
theorem screenA100000Block12800_12864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12800 screenA100000Boundary12864 screenA100000Rows12800_12864 :=
  screenA100000Block12800_12832.append screenA100000Block12832_12864

def screenA100000Rows12864_12928 : List CellEndpoint := screenA100000Rows12864_12896++screenA100000Rows12896_12928
theorem screenA100000Block12864_12928 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12864 screenA100000Boundary12928 screenA100000Rows12864_12928 :=
  screenA100000Block12864_12896.append screenA100000Block12896_12928

def screenA100000Rows12800_12928 : List CellEndpoint := screenA100000Rows12800_12864++screenA100000Rows12864_12928
theorem screenA100000Block12800_12928 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12800 screenA100000Boundary12928 screenA100000Rows12800_12928 :=
  screenA100000Block12800_12864.append screenA100000Block12864_12928

def screenA100000Rows12928_12992 : List CellEndpoint := screenA100000Rows12928_12960++screenA100000Rows12960_12992
theorem screenA100000Block12928_12992 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12928 screenA100000Boundary12992 screenA100000Rows12928_12992 :=
  screenA100000Block12928_12960.append screenA100000Block12960_12992

def screenA100000Rows12992_13056 : List CellEndpoint := screenA100000Rows12992_13024++screenA100000Rows13024_13056
theorem screenA100000Block12992_13056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12992 screenA100000Boundary13056 screenA100000Rows12992_13056 :=
  screenA100000Block12992_13024.append screenA100000Block13024_13056

def screenA100000Rows12928_13056 : List CellEndpoint := screenA100000Rows12928_12992++screenA100000Rows12992_13056
theorem screenA100000Block12928_13056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12928 screenA100000Boundary13056 screenA100000Rows12928_13056 :=
  screenA100000Block12928_12992.append screenA100000Block12992_13056

def screenA100000Rows12800_13056 : List CellEndpoint := screenA100000Rows12800_12928++screenA100000Rows12928_13056
theorem screenA100000Block12800_13056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12800 screenA100000Boundary13056 screenA100000Rows12800_13056 :=
  screenA100000Block12800_12928.append screenA100000Block12928_13056

end V8.RealModel.ScreenGrid
