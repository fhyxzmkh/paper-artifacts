import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data02816

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows02816_02848 : List CellEndpoint := screenExample100000Rows02816_02848

theorem screenA100000Block02816_02848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02816 screenA100000Boundary02848 screenA100000Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02816_02848.quantiles
  · exact screenExample100000Block02816_02848.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02848_02880 : List CellEndpoint := screenExample100000Rows02848_02880

theorem screenA100000Block02848_02880 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02848 screenA100000Boundary02880 screenA100000Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02848_02880.quantiles
  · exact screenExample100000Block02848_02880.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02880_02912 : List CellEndpoint := screenExample100000Rows02880_02912

theorem screenA100000Block02880_02912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02880 screenA100000Boundary02912 screenA100000Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02880_02912.quantiles
  · exact screenExample100000Block02880_02912.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02912_02944 : List CellEndpoint := screenExample100000Rows02912_02944

theorem screenA100000Block02912_02944 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02912 screenA100000Boundary02944 screenA100000Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02912_02944.quantiles
  · exact screenExample100000Block02912_02944.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02944_02976 : List CellEndpoint := screenExample100000Rows02944_02976

theorem screenA100000Block02944_02976 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02944 screenA100000Boundary02976 screenA100000Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02944_02976.quantiles
  · exact screenExample100000Block02944_02976.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02976_03008 : List CellEndpoint := screenExample100000Rows02976_03008

theorem screenA100000Block02976_03008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02976 screenA100000Boundary03008 screenA100000Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02976_03008.quantiles
  · exact screenExample100000Block02976_03008.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03008_03040 : List CellEndpoint := screenExample100000Rows03008_03040

theorem screenA100000Block03008_03040 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03008 screenA100000Boundary03040 screenA100000Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03008_03040.quantiles
  · exact screenExample100000Block03008_03040.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03040_03072 : List CellEndpoint := screenExample100000Rows03040_03072

theorem screenA100000Block03040_03072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03040 screenA100000Boundary03072 screenA100000Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03040_03072.quantiles
  · exact screenExample100000Block03040_03072.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02816_02880 : List CellEndpoint := screenA100000Rows02816_02848++screenA100000Rows02848_02880
theorem screenA100000Block02816_02880 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02816 screenA100000Boundary02880 screenA100000Rows02816_02880 :=
  screenA100000Block02816_02848.append screenA100000Block02848_02880

def screenA100000Rows02880_02944 : List CellEndpoint := screenA100000Rows02880_02912++screenA100000Rows02912_02944
theorem screenA100000Block02880_02944 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02880 screenA100000Boundary02944 screenA100000Rows02880_02944 :=
  screenA100000Block02880_02912.append screenA100000Block02912_02944

def screenA100000Rows02816_02944 : List CellEndpoint := screenA100000Rows02816_02880++screenA100000Rows02880_02944
theorem screenA100000Block02816_02944 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02816 screenA100000Boundary02944 screenA100000Rows02816_02944 :=
  screenA100000Block02816_02880.append screenA100000Block02880_02944

def screenA100000Rows02944_03008 : List CellEndpoint := screenA100000Rows02944_02976++screenA100000Rows02976_03008
theorem screenA100000Block02944_03008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02944 screenA100000Boundary03008 screenA100000Rows02944_03008 :=
  screenA100000Block02944_02976.append screenA100000Block02976_03008

def screenA100000Rows03008_03072 : List CellEndpoint := screenA100000Rows03008_03040++screenA100000Rows03040_03072
theorem screenA100000Block03008_03072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03008 screenA100000Boundary03072 screenA100000Rows03008_03072 :=
  screenA100000Block03008_03040.append screenA100000Block03040_03072

def screenA100000Rows02944_03072 : List CellEndpoint := screenA100000Rows02944_03008++screenA100000Rows03008_03072
theorem screenA100000Block02944_03072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02944 screenA100000Boundary03072 screenA100000Rows02944_03072 :=
  screenA100000Block02944_03008.append screenA100000Block03008_03072

def screenA100000Rows02816_03072 : List CellEndpoint := screenA100000Rows02816_02944++screenA100000Rows02944_03072
theorem screenA100000Block02816_03072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02816 screenA100000Boundary03072 screenA100000Rows02816_03072 :=
  screenA100000Block02816_02944.append screenA100000Block02944_03072

end V8.RealModel.ScreenGrid
