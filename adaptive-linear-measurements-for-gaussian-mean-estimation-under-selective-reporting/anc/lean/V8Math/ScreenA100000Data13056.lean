import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data13056

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows13056_13088 : List CellEndpoint := screenExample100000Rows13056_13088

theorem screenA100000Block13056_13088 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13056 screenA100000Boundary13088 screenA100000Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13056_13088.quantiles
  · exact screenExample100000Block13056_13088.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13088_13120 : List CellEndpoint := screenExample100000Rows13088_13120

theorem screenA100000Block13088_13120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13088 screenA100000Boundary13120 screenA100000Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13088_13120.quantiles
  · exact screenExample100000Block13088_13120.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13120_13152 : List CellEndpoint := screenExample100000Rows13120_13152

theorem screenA100000Block13120_13152 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13120 screenA100000Boundary13152 screenA100000Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13120_13152.quantiles
  · exact screenExample100000Block13120_13152.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13152_13184 : List CellEndpoint := screenExample100000Rows13152_13184

theorem screenA100000Block13152_13184 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13152 screenA100000Boundary13184 screenA100000Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13152_13184.quantiles
  · exact screenExample100000Block13152_13184.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13184_13216 : List CellEndpoint := screenExample100000Rows13184_13216

theorem screenA100000Block13184_13216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13184 screenA100000Boundary13216 screenA100000Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13184_13216.quantiles
  · exact screenExample100000Block13184_13216.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13216_13248 : List CellEndpoint := screenExample100000Rows13216_13248

theorem screenA100000Block13216_13248 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13216 screenA100000Boundary13248 screenA100000Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13216_13248.quantiles
  · exact screenExample100000Block13216_13248.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13248_13280 : List CellEndpoint := screenExample100000Rows13248_13280

theorem screenA100000Block13248_13280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13248 screenA100000Boundary13280 screenA100000Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13248_13280.quantiles
  · exact screenExample100000Block13248_13280.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13280_13312 : List CellEndpoint := screenExample100000Rows13280_13312

theorem screenA100000Block13280_13312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13280 screenA100000Boundary13312 screenA100000Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13280_13312.quantiles
  · exact screenExample100000Block13280_13312.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13056_13120 : List CellEndpoint := screenA100000Rows13056_13088++screenA100000Rows13088_13120
theorem screenA100000Block13056_13120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13056 screenA100000Boundary13120 screenA100000Rows13056_13120 :=
  screenA100000Block13056_13088.append screenA100000Block13088_13120

def screenA100000Rows13120_13184 : List CellEndpoint := screenA100000Rows13120_13152++screenA100000Rows13152_13184
theorem screenA100000Block13120_13184 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13120 screenA100000Boundary13184 screenA100000Rows13120_13184 :=
  screenA100000Block13120_13152.append screenA100000Block13152_13184

def screenA100000Rows13056_13184 : List CellEndpoint := screenA100000Rows13056_13120++screenA100000Rows13120_13184
theorem screenA100000Block13056_13184 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13056 screenA100000Boundary13184 screenA100000Rows13056_13184 :=
  screenA100000Block13056_13120.append screenA100000Block13120_13184

def screenA100000Rows13184_13248 : List CellEndpoint := screenA100000Rows13184_13216++screenA100000Rows13216_13248
theorem screenA100000Block13184_13248 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13184 screenA100000Boundary13248 screenA100000Rows13184_13248 :=
  screenA100000Block13184_13216.append screenA100000Block13216_13248

def screenA100000Rows13248_13312 : List CellEndpoint := screenA100000Rows13248_13280++screenA100000Rows13280_13312
theorem screenA100000Block13248_13312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13248 screenA100000Boundary13312 screenA100000Rows13248_13312 :=
  screenA100000Block13248_13280.append screenA100000Block13280_13312

def screenA100000Rows13184_13312 : List CellEndpoint := screenA100000Rows13184_13248++screenA100000Rows13248_13312
theorem screenA100000Block13184_13312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13184 screenA100000Boundary13312 screenA100000Rows13184_13312 :=
  screenA100000Block13184_13248.append screenA100000Block13248_13312

def screenA100000Rows13056_13312 : List CellEndpoint := screenA100000Rows13056_13184++screenA100000Rows13184_13312
theorem screenA100000Block13056_13312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13056 screenA100000Boundary13312 screenA100000Rows13056_13312 :=
  screenA100000Block13056_13184.append screenA100000Block13184_13312

end V8.RealModel.ScreenGrid
