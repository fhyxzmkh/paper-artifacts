import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data08704

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows08704_08736 : List CellEndpoint := screenExample100000Rows08704_08736

theorem screenA100000Block08704_08736 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08704 screenA100000Boundary08736 screenA100000Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08704_08736.quantiles
  · exact screenExample100000Block08704_08736.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08736_08768 : List CellEndpoint := screenExample100000Rows08736_08768

theorem screenA100000Block08736_08768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08736 screenA100000Boundary08768 screenA100000Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08736_08768.quantiles
  · exact screenExample100000Block08736_08768.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08768_08800 : List CellEndpoint := screenExample100000Rows08768_08800

theorem screenA100000Block08768_08800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08768 screenA100000Boundary08800 screenA100000Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08768_08800.quantiles
  · exact screenExample100000Block08768_08800.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08800_08832 : List CellEndpoint := screenExample100000Rows08800_08832

theorem screenA100000Block08800_08832 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08800 screenA100000Boundary08832 screenA100000Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08800_08832.quantiles
  · exact screenExample100000Block08800_08832.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08832_08864 : List CellEndpoint := screenExample100000Rows08832_08864

theorem screenA100000Block08832_08864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08832 screenA100000Boundary08864 screenA100000Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08832_08864.quantiles
  · exact screenExample100000Block08832_08864.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08864_08896 : List CellEndpoint := screenExample100000Rows08864_08896

theorem screenA100000Block08864_08896 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08864 screenA100000Boundary08896 screenA100000Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08864_08896.quantiles
  · exact screenExample100000Block08864_08896.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08896_08928 : List CellEndpoint := screenExample100000Rows08896_08928

theorem screenA100000Block08896_08928 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08896 screenA100000Boundary08928 screenA100000Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08896_08928.quantiles
  · exact screenExample100000Block08896_08928.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08928_08960 : List CellEndpoint := screenExample100000Rows08928_08960

theorem screenA100000Block08928_08960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08928 screenA100000Boundary08960 screenA100000Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08928_08960.quantiles
  · exact screenExample100000Block08928_08960.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08704_08768 : List CellEndpoint := screenA100000Rows08704_08736++screenA100000Rows08736_08768
theorem screenA100000Block08704_08768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08704 screenA100000Boundary08768 screenA100000Rows08704_08768 :=
  screenA100000Block08704_08736.append screenA100000Block08736_08768

def screenA100000Rows08768_08832 : List CellEndpoint := screenA100000Rows08768_08800++screenA100000Rows08800_08832
theorem screenA100000Block08768_08832 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08768 screenA100000Boundary08832 screenA100000Rows08768_08832 :=
  screenA100000Block08768_08800.append screenA100000Block08800_08832

def screenA100000Rows08704_08832 : List CellEndpoint := screenA100000Rows08704_08768++screenA100000Rows08768_08832
theorem screenA100000Block08704_08832 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08704 screenA100000Boundary08832 screenA100000Rows08704_08832 :=
  screenA100000Block08704_08768.append screenA100000Block08768_08832

def screenA100000Rows08832_08896 : List CellEndpoint := screenA100000Rows08832_08864++screenA100000Rows08864_08896
theorem screenA100000Block08832_08896 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08832 screenA100000Boundary08896 screenA100000Rows08832_08896 :=
  screenA100000Block08832_08864.append screenA100000Block08864_08896

def screenA100000Rows08896_08960 : List CellEndpoint := screenA100000Rows08896_08928++screenA100000Rows08928_08960
theorem screenA100000Block08896_08960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08896 screenA100000Boundary08960 screenA100000Rows08896_08960 :=
  screenA100000Block08896_08928.append screenA100000Block08928_08960

def screenA100000Rows08832_08960 : List CellEndpoint := screenA100000Rows08832_08896++screenA100000Rows08896_08960
theorem screenA100000Block08832_08960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08832 screenA100000Boundary08960 screenA100000Rows08832_08960 :=
  screenA100000Block08832_08896.append screenA100000Block08896_08960

def screenA100000Rows08704_08960 : List CellEndpoint := screenA100000Rows08704_08832++screenA100000Rows08832_08960
theorem screenA100000Block08704_08960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08704 screenA100000Boundary08960 screenA100000Rows08704_08960 :=
  screenA100000Block08704_08832.append screenA100000Block08832_08960

end V8.RealModel.ScreenGrid
