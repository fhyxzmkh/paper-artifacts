import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data08960

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows08960_08992 : List CellEndpoint := screenExample100000Rows08960_08992

theorem screenA100000Block08960_08992 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08960 screenA100000Boundary08992 screenA100000Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08960_08992.quantiles
  · exact screenExample100000Block08960_08992.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08992_09024 : List CellEndpoint := screenExample100000Rows08992_09024

theorem screenA100000Block08992_09024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08992 screenA100000Boundary09024 screenA100000Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08992_09024.quantiles
  · exact screenExample100000Block08992_09024.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09024_09056 : List CellEndpoint := screenExample100000Rows09024_09056

theorem screenA100000Block09024_09056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09024 screenA100000Boundary09056 screenA100000Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09024_09056.quantiles
  · exact screenExample100000Block09024_09056.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09056_09088 : List CellEndpoint := screenExample100000Rows09056_09088

theorem screenA100000Block09056_09088 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09056 screenA100000Boundary09088 screenA100000Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09056_09088.quantiles
  · exact screenExample100000Block09056_09088.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09088_09120 : List CellEndpoint := screenExample100000Rows09088_09120

theorem screenA100000Block09088_09120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09088 screenA100000Boundary09120 screenA100000Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09088_09120.quantiles
  · exact screenExample100000Block09088_09120.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09120_09152 : List CellEndpoint := screenExample100000Rows09120_09152

theorem screenA100000Block09120_09152 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09120 screenA100000Boundary09152 screenA100000Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09120_09152.quantiles
  · exact screenExample100000Block09120_09152.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09152_09184 : List CellEndpoint := screenExample100000Rows09152_09184

theorem screenA100000Block09152_09184 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09152 screenA100000Boundary09184 screenA100000Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09152_09184.quantiles
  · exact screenExample100000Block09152_09184.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09184_09216 : List CellEndpoint := screenExample100000Rows09184_09216

theorem screenA100000Block09184_09216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09184 screenA100000Boundary09216 screenA100000Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09184_09216.quantiles
  · exact screenExample100000Block09184_09216.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08960_09024 : List CellEndpoint := screenA100000Rows08960_08992++screenA100000Rows08992_09024
theorem screenA100000Block08960_09024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08960 screenA100000Boundary09024 screenA100000Rows08960_09024 :=
  screenA100000Block08960_08992.append screenA100000Block08992_09024

def screenA100000Rows09024_09088 : List CellEndpoint := screenA100000Rows09024_09056++screenA100000Rows09056_09088
theorem screenA100000Block09024_09088 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09024 screenA100000Boundary09088 screenA100000Rows09024_09088 :=
  screenA100000Block09024_09056.append screenA100000Block09056_09088

def screenA100000Rows08960_09088 : List CellEndpoint := screenA100000Rows08960_09024++screenA100000Rows09024_09088
theorem screenA100000Block08960_09088 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08960 screenA100000Boundary09088 screenA100000Rows08960_09088 :=
  screenA100000Block08960_09024.append screenA100000Block09024_09088

def screenA100000Rows09088_09152 : List CellEndpoint := screenA100000Rows09088_09120++screenA100000Rows09120_09152
theorem screenA100000Block09088_09152 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09088 screenA100000Boundary09152 screenA100000Rows09088_09152 :=
  screenA100000Block09088_09120.append screenA100000Block09120_09152

def screenA100000Rows09152_09216 : List CellEndpoint := screenA100000Rows09152_09184++screenA100000Rows09184_09216
theorem screenA100000Block09152_09216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09152 screenA100000Boundary09216 screenA100000Rows09152_09216 :=
  screenA100000Block09152_09184.append screenA100000Block09184_09216

def screenA100000Rows09088_09216 : List CellEndpoint := screenA100000Rows09088_09152++screenA100000Rows09152_09216
theorem screenA100000Block09088_09216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09088 screenA100000Boundary09216 screenA100000Rows09088_09216 :=
  screenA100000Block09088_09152.append screenA100000Block09152_09216

def screenA100000Rows08960_09216 : List CellEndpoint := screenA100000Rows08960_09088++screenA100000Rows09088_09216
theorem screenA100000Block08960_09216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08960 screenA100000Boundary09216 screenA100000Rows08960_09216 :=
  screenA100000Block08960_09088.append screenA100000Block09088_09216

end V8.RealModel.ScreenGrid
