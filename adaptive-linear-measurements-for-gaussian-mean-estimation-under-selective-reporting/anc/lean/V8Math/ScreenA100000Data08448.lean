import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data08448

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows08448_08480 : List CellEndpoint := screenExample100000Rows08448_08480

theorem screenA100000Block08448_08480 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08448 screenA100000Boundary08480 screenA100000Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08448_08480.quantiles
  · exact screenExample100000Block08448_08480.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08480_08512 : List CellEndpoint := screenExample100000Rows08480_08512

theorem screenA100000Block08480_08512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08480 screenA100000Boundary08512 screenA100000Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08480_08512.quantiles
  · exact screenExample100000Block08480_08512.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08512_08544 : List CellEndpoint := screenExample100000Rows08512_08544

theorem screenA100000Block08512_08544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08512 screenA100000Boundary08544 screenA100000Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08512_08544.quantiles
  · exact screenExample100000Block08512_08544.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08544_08576 : List CellEndpoint := screenExample100000Rows08544_08576

theorem screenA100000Block08544_08576 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08544 screenA100000Boundary08576 screenA100000Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08544_08576.quantiles
  · exact screenExample100000Block08544_08576.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08576_08608 : List CellEndpoint := screenExample100000Rows08576_08608

theorem screenA100000Block08576_08608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08576 screenA100000Boundary08608 screenA100000Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08576_08608.quantiles
  · exact screenExample100000Block08576_08608.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08608_08640 : List CellEndpoint := screenExample100000Rows08608_08640

theorem screenA100000Block08608_08640 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08608 screenA100000Boundary08640 screenA100000Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08608_08640.quantiles
  · exact screenExample100000Block08608_08640.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08640_08672 : List CellEndpoint := screenExample100000Rows08640_08672

theorem screenA100000Block08640_08672 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08640 screenA100000Boundary08672 screenA100000Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08640_08672.quantiles
  · exact screenExample100000Block08640_08672.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08672_08704 : List CellEndpoint := screenExample100000Rows08672_08704

theorem screenA100000Block08672_08704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08672 screenA100000Boundary08704 screenA100000Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08672_08704.quantiles
  · exact screenExample100000Block08672_08704.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08448_08512 : List CellEndpoint := screenA100000Rows08448_08480++screenA100000Rows08480_08512
theorem screenA100000Block08448_08512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08448 screenA100000Boundary08512 screenA100000Rows08448_08512 :=
  screenA100000Block08448_08480.append screenA100000Block08480_08512

def screenA100000Rows08512_08576 : List CellEndpoint := screenA100000Rows08512_08544++screenA100000Rows08544_08576
theorem screenA100000Block08512_08576 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08512 screenA100000Boundary08576 screenA100000Rows08512_08576 :=
  screenA100000Block08512_08544.append screenA100000Block08544_08576

def screenA100000Rows08448_08576 : List CellEndpoint := screenA100000Rows08448_08512++screenA100000Rows08512_08576
theorem screenA100000Block08448_08576 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08448 screenA100000Boundary08576 screenA100000Rows08448_08576 :=
  screenA100000Block08448_08512.append screenA100000Block08512_08576

def screenA100000Rows08576_08640 : List CellEndpoint := screenA100000Rows08576_08608++screenA100000Rows08608_08640
theorem screenA100000Block08576_08640 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08576 screenA100000Boundary08640 screenA100000Rows08576_08640 :=
  screenA100000Block08576_08608.append screenA100000Block08608_08640

def screenA100000Rows08640_08704 : List CellEndpoint := screenA100000Rows08640_08672++screenA100000Rows08672_08704
theorem screenA100000Block08640_08704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08640 screenA100000Boundary08704 screenA100000Rows08640_08704 :=
  screenA100000Block08640_08672.append screenA100000Block08672_08704

def screenA100000Rows08576_08704 : List CellEndpoint := screenA100000Rows08576_08640++screenA100000Rows08640_08704
theorem screenA100000Block08576_08704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08576 screenA100000Boundary08704 screenA100000Rows08576_08704 :=
  screenA100000Block08576_08640.append screenA100000Block08640_08704

def screenA100000Rows08448_08704 : List CellEndpoint := screenA100000Rows08448_08576++screenA100000Rows08576_08704
theorem screenA100000Block08448_08704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08448 screenA100000Boundary08704 screenA100000Rows08448_08704 :=
  screenA100000Block08448_08576.append screenA100000Block08576_08704

end V8.RealModel.ScreenGrid
