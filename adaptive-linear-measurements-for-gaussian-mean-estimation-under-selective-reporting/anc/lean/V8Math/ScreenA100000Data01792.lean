import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data01792

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows01792_01824 : List CellEndpoint := screenExample100000Rows01792_01824

theorem screenA100000Block01792_01824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01792 screenA100000Boundary01824 screenA100000Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01792_01824.quantiles
  · exact screenExample100000Block01792_01824.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01824_01856 : List CellEndpoint := screenExample100000Rows01824_01856

theorem screenA100000Block01824_01856 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01824 screenA100000Boundary01856 screenA100000Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01824_01856.quantiles
  · exact screenExample100000Block01824_01856.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01856_01888 : List CellEndpoint := screenExample100000Rows01856_01888

theorem screenA100000Block01856_01888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01856 screenA100000Boundary01888 screenA100000Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01856_01888.quantiles
  · exact screenExample100000Block01856_01888.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01888_01920 : List CellEndpoint := screenExample100000Rows01888_01920

theorem screenA100000Block01888_01920 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01888 screenA100000Boundary01920 screenA100000Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01888_01920.quantiles
  · exact screenExample100000Block01888_01920.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01920_01952 : List CellEndpoint := screenExample100000Rows01920_01952

theorem screenA100000Block01920_01952 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01920 screenA100000Boundary01952 screenA100000Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01920_01952.quantiles
  · exact screenExample100000Block01920_01952.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01952_01984 : List CellEndpoint := screenExample100000Rows01952_01984

theorem screenA100000Block01952_01984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01952 screenA100000Boundary01984 screenA100000Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01952_01984.quantiles
  · exact screenExample100000Block01952_01984.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01984_02016 : List CellEndpoint := screenExample100000Rows01984_02016

theorem screenA100000Block01984_02016 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01984 screenA100000Boundary02016 screenA100000Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01984_02016.quantiles
  · exact screenExample100000Block01984_02016.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02016_02048 : List CellEndpoint := screenExample100000Rows02016_02048

theorem screenA100000Block02016_02048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02016 screenA100000Boundary02048 screenA100000Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02016_02048.quantiles
  · exact screenExample100000Block02016_02048.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01792_01856 : List CellEndpoint := screenA100000Rows01792_01824++screenA100000Rows01824_01856
theorem screenA100000Block01792_01856 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01792 screenA100000Boundary01856 screenA100000Rows01792_01856 :=
  screenA100000Block01792_01824.append screenA100000Block01824_01856

def screenA100000Rows01856_01920 : List CellEndpoint := screenA100000Rows01856_01888++screenA100000Rows01888_01920
theorem screenA100000Block01856_01920 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01856 screenA100000Boundary01920 screenA100000Rows01856_01920 :=
  screenA100000Block01856_01888.append screenA100000Block01888_01920

def screenA100000Rows01792_01920 : List CellEndpoint := screenA100000Rows01792_01856++screenA100000Rows01856_01920
theorem screenA100000Block01792_01920 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01792 screenA100000Boundary01920 screenA100000Rows01792_01920 :=
  screenA100000Block01792_01856.append screenA100000Block01856_01920

def screenA100000Rows01920_01984 : List CellEndpoint := screenA100000Rows01920_01952++screenA100000Rows01952_01984
theorem screenA100000Block01920_01984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01920 screenA100000Boundary01984 screenA100000Rows01920_01984 :=
  screenA100000Block01920_01952.append screenA100000Block01952_01984

def screenA100000Rows01984_02048 : List CellEndpoint := screenA100000Rows01984_02016++screenA100000Rows02016_02048
theorem screenA100000Block01984_02048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01984 screenA100000Boundary02048 screenA100000Rows01984_02048 :=
  screenA100000Block01984_02016.append screenA100000Block02016_02048

def screenA100000Rows01920_02048 : List CellEndpoint := screenA100000Rows01920_01984++screenA100000Rows01984_02048
theorem screenA100000Block01920_02048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01920 screenA100000Boundary02048 screenA100000Rows01920_02048 :=
  screenA100000Block01920_01984.append screenA100000Block01984_02048

def screenA100000Rows01792_02048 : List CellEndpoint := screenA100000Rows01792_01920++screenA100000Rows01920_02048
theorem screenA100000Block01792_02048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01792 screenA100000Boundary02048 screenA100000Rows01792_02048 :=
  screenA100000Block01792_01920.append screenA100000Block01920_02048

end V8.RealModel.ScreenGrid
