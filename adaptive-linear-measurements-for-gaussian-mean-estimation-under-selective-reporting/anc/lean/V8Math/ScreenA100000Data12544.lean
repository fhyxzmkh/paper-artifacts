import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data12544

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows12544_12576 : List CellEndpoint := screenExample100000Rows12544_12576

theorem screenA100000Block12544_12576 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12544 screenA100000Boundary12576 screenA100000Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12544_12576.quantiles
  · exact screenExample100000Block12544_12576.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12576_12608 : List CellEndpoint := screenExample100000Rows12576_12608

theorem screenA100000Block12576_12608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12576 screenA100000Boundary12608 screenA100000Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12576_12608.quantiles
  · exact screenExample100000Block12576_12608.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12608_12640 : List CellEndpoint := screenExample100000Rows12608_12640

theorem screenA100000Block12608_12640 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12608 screenA100000Boundary12640 screenA100000Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12608_12640.quantiles
  · exact screenExample100000Block12608_12640.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12640_12660 : List CellEndpoint := screenExample100000Rows12640_12660

theorem screenA100000Block12640_12660 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12640 screenA100000Boundary12660 screenA100000Rows12640_12660 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12640_12660.quantiles
  · exact screenExample100000Block12640_12660.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12660_12672 : List CellEndpoint := screenExample100000Rows12660_12672

theorem screenA100000Block12660_12672 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12660 screenA100000Boundary12672 screenA100000Rows12660_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12660_12672.quantiles
  · exact screenExample100000Block12660_12672.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12672_12704 : List CellEndpoint := screenExample100000Rows12672_12704

theorem screenA100000Block12672_12704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12672 screenA100000Boundary12704 screenA100000Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12672_12704.quantiles
  · exact screenExample100000Block12672_12704.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12704_12736 : List CellEndpoint := screenExample100000Rows12704_12736

theorem screenA100000Block12704_12736 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12704 screenA100000Boundary12736 screenA100000Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12704_12736.quantiles
  · exact screenExample100000Block12704_12736.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12736_12768 : List CellEndpoint := screenExample100000Rows12736_12768

theorem screenA100000Block12736_12768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12736 screenA100000Boundary12768 screenA100000Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12736_12768.quantiles
  · exact screenExample100000Block12736_12768.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12768_12800 : List CellEndpoint := screenExample100000Rows12768_12800

theorem screenA100000Block12768_12800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12768 screenA100000Boundary12800 screenA100000Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12768_12800.quantiles
  · exact screenExample100000Block12768_12800.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12544_12608 : List CellEndpoint := screenA100000Rows12544_12576++screenA100000Rows12576_12608
theorem screenA100000Block12544_12608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12544 screenA100000Boundary12608 screenA100000Rows12544_12608 :=
  screenA100000Block12544_12576.append screenA100000Block12576_12608

def screenA100000Rows12608_12660 : List CellEndpoint := screenA100000Rows12608_12640++screenA100000Rows12640_12660
theorem screenA100000Block12608_12660 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12608 screenA100000Boundary12660 screenA100000Rows12608_12660 :=
  screenA100000Block12608_12640.append screenA100000Block12640_12660

def screenA100000Rows12544_12660 : List CellEndpoint := screenA100000Rows12544_12608++screenA100000Rows12608_12660
theorem screenA100000Block12544_12660 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12544 screenA100000Boundary12660 screenA100000Rows12544_12660 :=
  screenA100000Block12544_12608.append screenA100000Block12608_12660

def screenA100000Rows12660_12704 : List CellEndpoint := screenA100000Rows12660_12672++screenA100000Rows12672_12704
theorem screenA100000Block12660_12704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12660 screenA100000Boundary12704 screenA100000Rows12660_12704 :=
  screenA100000Block12660_12672.append screenA100000Block12672_12704

def screenA100000Rows12736_12800 : List CellEndpoint := screenA100000Rows12736_12768++screenA100000Rows12768_12800
theorem screenA100000Block12736_12800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12736 screenA100000Boundary12800 screenA100000Rows12736_12800 :=
  screenA100000Block12736_12768.append screenA100000Block12768_12800

def screenA100000Rows12704_12800 : List CellEndpoint := screenA100000Rows12704_12736++screenA100000Rows12736_12800
theorem screenA100000Block12704_12800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12704 screenA100000Boundary12800 screenA100000Rows12704_12800 :=
  screenA100000Block12704_12736.append screenA100000Block12736_12800

def screenA100000Rows12660_12800 : List CellEndpoint := screenA100000Rows12660_12704++screenA100000Rows12704_12800
theorem screenA100000Block12660_12800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12660 screenA100000Boundary12800 screenA100000Rows12660_12800 :=
  screenA100000Block12660_12704.append screenA100000Block12704_12800

def screenA100000Rows12544_12800 : List CellEndpoint := screenA100000Rows12544_12660++screenA100000Rows12660_12800
theorem screenA100000Block12544_12800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12544 screenA100000Boundary12800 screenA100000Rows12544_12800 :=
  screenA100000Block12544_12660.append screenA100000Block12660_12800

end V8.RealModel.ScreenGrid
