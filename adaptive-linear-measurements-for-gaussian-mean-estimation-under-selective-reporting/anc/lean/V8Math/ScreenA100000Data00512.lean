import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data00512

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows00512_00544 : List CellEndpoint := screenExample100000Rows00512_00544

theorem screenA100000Block00512_00544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00512 screenA100000Boundary00544 screenA100000Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00512_00544.quantiles
  · exact screenExample100000Block00512_00544.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00544_00576 : List CellEndpoint := screenExample100000Rows00544_00576

theorem screenA100000Block00544_00576 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00544 screenA100000Boundary00576 screenA100000Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00544_00576.quantiles
  · exact screenExample100000Block00544_00576.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00576_00608 : List CellEndpoint := screenExample100000Rows00576_00608

theorem screenA100000Block00576_00608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00576 screenA100000Boundary00608 screenA100000Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00576_00608.quantiles
  · exact screenExample100000Block00576_00608.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00608_00640 : List CellEndpoint := screenExample100000Rows00608_00640

theorem screenA100000Block00608_00640 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00608 screenA100000Boundary00640 screenA100000Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00608_00640.quantiles
  · exact screenExample100000Block00608_00640.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00640_00672 : List CellEndpoint := screenExample100000Rows00640_00672

theorem screenA100000Block00640_00672 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00640 screenA100000Boundary00672 screenA100000Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00640_00672.quantiles
  · exact screenExample100000Block00640_00672.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00672_00704 : List CellEndpoint := screenExample100000Rows00672_00704

theorem screenA100000Block00672_00704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00672 screenA100000Boundary00704 screenA100000Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00672_00704.quantiles
  · exact screenExample100000Block00672_00704.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00704_00736 : List CellEndpoint := screenExample100000Rows00704_00736

theorem screenA100000Block00704_00736 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00704 screenA100000Boundary00736 screenA100000Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00704_00736.quantiles
  · exact screenExample100000Block00704_00736.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00736_00768 : List CellEndpoint := screenExample100000Rows00736_00768

theorem screenA100000Block00736_00768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00736 screenA100000Boundary00768 screenA100000Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00736_00768.quantiles
  · exact screenExample100000Block00736_00768.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00512_00576 : List CellEndpoint := screenA100000Rows00512_00544++screenA100000Rows00544_00576
theorem screenA100000Block00512_00576 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00512 screenA100000Boundary00576 screenA100000Rows00512_00576 :=
  screenA100000Block00512_00544.append screenA100000Block00544_00576

def screenA100000Rows00576_00640 : List CellEndpoint := screenA100000Rows00576_00608++screenA100000Rows00608_00640
theorem screenA100000Block00576_00640 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00576 screenA100000Boundary00640 screenA100000Rows00576_00640 :=
  screenA100000Block00576_00608.append screenA100000Block00608_00640

def screenA100000Rows00512_00640 : List CellEndpoint := screenA100000Rows00512_00576++screenA100000Rows00576_00640
theorem screenA100000Block00512_00640 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00512 screenA100000Boundary00640 screenA100000Rows00512_00640 :=
  screenA100000Block00512_00576.append screenA100000Block00576_00640

def screenA100000Rows00640_00704 : List CellEndpoint := screenA100000Rows00640_00672++screenA100000Rows00672_00704
theorem screenA100000Block00640_00704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00640 screenA100000Boundary00704 screenA100000Rows00640_00704 :=
  screenA100000Block00640_00672.append screenA100000Block00672_00704

def screenA100000Rows00704_00768 : List CellEndpoint := screenA100000Rows00704_00736++screenA100000Rows00736_00768
theorem screenA100000Block00704_00768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00704 screenA100000Boundary00768 screenA100000Rows00704_00768 :=
  screenA100000Block00704_00736.append screenA100000Block00736_00768

def screenA100000Rows00640_00768 : List CellEndpoint := screenA100000Rows00640_00704++screenA100000Rows00704_00768
theorem screenA100000Block00640_00768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00640 screenA100000Boundary00768 screenA100000Rows00640_00768 :=
  screenA100000Block00640_00704.append screenA100000Block00704_00768

def screenA100000Rows00512_00768 : List CellEndpoint := screenA100000Rows00512_00640++screenA100000Rows00640_00768
theorem screenA100000Block00512_00768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00512 screenA100000Boundary00768 screenA100000Rows00512_00768 :=
  screenA100000Block00512_00640.append screenA100000Block00640_00768

end V8.RealModel.ScreenGrid
