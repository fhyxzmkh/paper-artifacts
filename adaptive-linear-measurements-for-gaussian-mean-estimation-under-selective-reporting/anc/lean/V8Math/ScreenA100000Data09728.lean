import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data09728

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows09728_09760 : List CellEndpoint := screenExample100000Rows09728_09760

theorem screenA100000Block09728_09760 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09728 screenA100000Boundary09760 screenA100000Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09728_09760.quantiles
  · exact screenExample100000Block09728_09760.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09760_09792 : List CellEndpoint := screenExample100000Rows09760_09792

theorem screenA100000Block09760_09792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09760 screenA100000Boundary09792 screenA100000Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09760_09792.quantiles
  · exact screenExample100000Block09760_09792.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09792_09824 : List CellEndpoint := screenExample100000Rows09792_09824

theorem screenA100000Block09792_09824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09792 screenA100000Boundary09824 screenA100000Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09792_09824.quantiles
  · exact screenExample100000Block09792_09824.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09824_09856 : List CellEndpoint := screenExample100000Rows09824_09856

theorem screenA100000Block09824_09856 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09824 screenA100000Boundary09856 screenA100000Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09824_09856.quantiles
  · exact screenExample100000Block09824_09856.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09856_09888 : List CellEndpoint := screenExample100000Rows09856_09888

theorem screenA100000Block09856_09888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09856 screenA100000Boundary09888 screenA100000Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09856_09888.quantiles
  · exact screenExample100000Block09856_09888.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09888_09920 : List CellEndpoint := screenExample100000Rows09888_09920

theorem screenA100000Block09888_09920 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09888 screenA100000Boundary09920 screenA100000Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09888_09920.quantiles
  · exact screenExample100000Block09888_09920.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09920_09952 : List CellEndpoint := screenExample100000Rows09920_09952

theorem screenA100000Block09920_09952 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09920 screenA100000Boundary09952 screenA100000Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09920_09952.quantiles
  · exact screenExample100000Block09920_09952.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09952_09984 : List CellEndpoint := screenExample100000Rows09952_09984

theorem screenA100000Block09952_09984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09952 screenA100000Boundary09984 screenA100000Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09952_09984.quantiles
  · exact screenExample100000Block09952_09984.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09728_09792 : List CellEndpoint := screenA100000Rows09728_09760++screenA100000Rows09760_09792
theorem screenA100000Block09728_09792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09728 screenA100000Boundary09792 screenA100000Rows09728_09792 :=
  screenA100000Block09728_09760.append screenA100000Block09760_09792

def screenA100000Rows09792_09856 : List CellEndpoint := screenA100000Rows09792_09824++screenA100000Rows09824_09856
theorem screenA100000Block09792_09856 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09792 screenA100000Boundary09856 screenA100000Rows09792_09856 :=
  screenA100000Block09792_09824.append screenA100000Block09824_09856

def screenA100000Rows09728_09856 : List CellEndpoint := screenA100000Rows09728_09792++screenA100000Rows09792_09856
theorem screenA100000Block09728_09856 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09728 screenA100000Boundary09856 screenA100000Rows09728_09856 :=
  screenA100000Block09728_09792.append screenA100000Block09792_09856

def screenA100000Rows09856_09920 : List CellEndpoint := screenA100000Rows09856_09888++screenA100000Rows09888_09920
theorem screenA100000Block09856_09920 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09856 screenA100000Boundary09920 screenA100000Rows09856_09920 :=
  screenA100000Block09856_09888.append screenA100000Block09888_09920

def screenA100000Rows09920_09984 : List CellEndpoint := screenA100000Rows09920_09952++screenA100000Rows09952_09984
theorem screenA100000Block09920_09984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09920 screenA100000Boundary09984 screenA100000Rows09920_09984 :=
  screenA100000Block09920_09952.append screenA100000Block09952_09984

def screenA100000Rows09856_09984 : List CellEndpoint := screenA100000Rows09856_09920++screenA100000Rows09920_09984
theorem screenA100000Block09856_09984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09856 screenA100000Boundary09984 screenA100000Rows09856_09984 :=
  screenA100000Block09856_09920.append screenA100000Block09920_09984

def screenA100000Rows09728_09984 : List CellEndpoint := screenA100000Rows09728_09856++screenA100000Rows09856_09984
theorem screenA100000Block09728_09984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09728 screenA100000Boundary09984 screenA100000Rows09728_09984 :=
  screenA100000Block09728_09856.append screenA100000Block09856_09984

end V8.RealModel.ScreenGrid
