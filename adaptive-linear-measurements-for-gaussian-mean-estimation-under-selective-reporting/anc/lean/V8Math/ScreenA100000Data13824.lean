import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data13824

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows13824_13856 : List CellEndpoint := screenExample100000Rows13824_13856

theorem screenA100000Block13824_13856 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13824 screenA100000Boundary13856 screenA100000Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13824_13856.quantiles
  · exact screenExample100000Block13824_13856.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13856_13888 : List CellEndpoint := screenExample100000Rows13856_13888

theorem screenA100000Block13856_13888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13856 screenA100000Boundary13888 screenA100000Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13856_13888.quantiles
  · exact screenExample100000Block13856_13888.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13888_13920 : List CellEndpoint := screenExample100000Rows13888_13920

theorem screenA100000Block13888_13920 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13888 screenA100000Boundary13920 screenA100000Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13888_13920.quantiles
  · exact screenExample100000Block13888_13920.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13920_13952 : List CellEndpoint := screenExample100000Rows13920_13952

theorem screenA100000Block13920_13952 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13920 screenA100000Boundary13952 screenA100000Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13920_13952.quantiles
  · exact screenExample100000Block13920_13952.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13952_13984 : List CellEndpoint := screenExample100000Rows13952_13984

theorem screenA100000Block13952_13984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13952 screenA100000Boundary13984 screenA100000Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13952_13984.quantiles
  · exact screenExample100000Block13952_13984.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13984_14016 : List CellEndpoint := screenExample100000Rows13984_14016

theorem screenA100000Block13984_14016 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13984 screenA100000Boundary14016 screenA100000Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13984_14016.quantiles
  · exact screenExample100000Block13984_14016.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14016_14048 : List CellEndpoint := screenExample100000Rows14016_14048

theorem screenA100000Block14016_14048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14016 screenA100000Boundary14048 screenA100000Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14016_14048.quantiles
  · exact screenExample100000Block14016_14048.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14048_14080 : List CellEndpoint := screenExample100000Rows14048_14080

theorem screenA100000Block14048_14080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14048 screenA100000Boundary14080 screenA100000Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14048_14080.quantiles
  · exact screenExample100000Block14048_14080.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13824_13888 : List CellEndpoint := screenA100000Rows13824_13856++screenA100000Rows13856_13888
theorem screenA100000Block13824_13888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13824 screenA100000Boundary13888 screenA100000Rows13824_13888 :=
  screenA100000Block13824_13856.append screenA100000Block13856_13888

def screenA100000Rows13888_13952 : List CellEndpoint := screenA100000Rows13888_13920++screenA100000Rows13920_13952
theorem screenA100000Block13888_13952 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13888 screenA100000Boundary13952 screenA100000Rows13888_13952 :=
  screenA100000Block13888_13920.append screenA100000Block13920_13952

def screenA100000Rows13824_13952 : List CellEndpoint := screenA100000Rows13824_13888++screenA100000Rows13888_13952
theorem screenA100000Block13824_13952 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13824 screenA100000Boundary13952 screenA100000Rows13824_13952 :=
  screenA100000Block13824_13888.append screenA100000Block13888_13952

def screenA100000Rows13952_14016 : List CellEndpoint := screenA100000Rows13952_13984++screenA100000Rows13984_14016
theorem screenA100000Block13952_14016 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13952 screenA100000Boundary14016 screenA100000Rows13952_14016 :=
  screenA100000Block13952_13984.append screenA100000Block13984_14016

def screenA100000Rows14016_14080 : List CellEndpoint := screenA100000Rows14016_14048++screenA100000Rows14048_14080
theorem screenA100000Block14016_14080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14016 screenA100000Boundary14080 screenA100000Rows14016_14080 :=
  screenA100000Block14016_14048.append screenA100000Block14048_14080

def screenA100000Rows13952_14080 : List CellEndpoint := screenA100000Rows13952_14016++screenA100000Rows14016_14080
theorem screenA100000Block13952_14080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13952 screenA100000Boundary14080 screenA100000Rows13952_14080 :=
  screenA100000Block13952_14016.append screenA100000Block14016_14080

def screenA100000Rows13824_14080 : List CellEndpoint := screenA100000Rows13824_13952++screenA100000Rows13952_14080
theorem screenA100000Block13824_14080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13824 screenA100000Boundary14080 screenA100000Rows13824_14080 :=
  screenA100000Block13824_13952.append screenA100000Block13952_14080

end V8.RealModel.ScreenGrid
