import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data09216

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows09216_09248 : List CellEndpoint := screenExample100000Rows09216_09248

theorem screenA100000Block09216_09248 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09216 screenA100000Boundary09248 screenA100000Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09216_09248.quantiles
  · exact screenExample100000Block09216_09248.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09248_09280 : List CellEndpoint := screenExample100000Rows09248_09280

theorem screenA100000Block09248_09280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09248 screenA100000Boundary09280 screenA100000Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09248_09280.quantiles
  · exact screenExample100000Block09248_09280.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09280_09312 : List CellEndpoint := screenExample100000Rows09280_09312

theorem screenA100000Block09280_09312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09280 screenA100000Boundary09312 screenA100000Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09280_09312.quantiles
  · exact screenExample100000Block09280_09312.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09312_09344 : List CellEndpoint := screenExample100000Rows09312_09344

theorem screenA100000Block09312_09344 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09312 screenA100000Boundary09344 screenA100000Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09312_09344.quantiles
  · exact screenExample100000Block09312_09344.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09344_09376 : List CellEndpoint := screenExample100000Rows09344_09376

theorem screenA100000Block09344_09376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09344 screenA100000Boundary09376 screenA100000Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09344_09376.quantiles
  · exact screenExample100000Block09344_09376.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09376_09408 : List CellEndpoint := screenExample100000Rows09376_09408

theorem screenA100000Block09376_09408 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09376 screenA100000Boundary09408 screenA100000Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09376_09408.quantiles
  · exact screenExample100000Block09376_09408.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09408_09440 : List CellEndpoint := screenExample100000Rows09408_09440

theorem screenA100000Block09408_09440 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09408 screenA100000Boundary09440 screenA100000Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09408_09440.quantiles
  · exact screenExample100000Block09408_09440.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09440_09472 : List CellEndpoint := screenExample100000Rows09440_09472

theorem screenA100000Block09440_09472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09440 screenA100000Boundary09472 screenA100000Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09440_09472.quantiles
  · exact screenExample100000Block09440_09472.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09216_09280 : List CellEndpoint := screenA100000Rows09216_09248++screenA100000Rows09248_09280
theorem screenA100000Block09216_09280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09216 screenA100000Boundary09280 screenA100000Rows09216_09280 :=
  screenA100000Block09216_09248.append screenA100000Block09248_09280

def screenA100000Rows09280_09344 : List CellEndpoint := screenA100000Rows09280_09312++screenA100000Rows09312_09344
theorem screenA100000Block09280_09344 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09280 screenA100000Boundary09344 screenA100000Rows09280_09344 :=
  screenA100000Block09280_09312.append screenA100000Block09312_09344

def screenA100000Rows09216_09344 : List CellEndpoint := screenA100000Rows09216_09280++screenA100000Rows09280_09344
theorem screenA100000Block09216_09344 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09216 screenA100000Boundary09344 screenA100000Rows09216_09344 :=
  screenA100000Block09216_09280.append screenA100000Block09280_09344

def screenA100000Rows09344_09408 : List CellEndpoint := screenA100000Rows09344_09376++screenA100000Rows09376_09408
theorem screenA100000Block09344_09408 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09344 screenA100000Boundary09408 screenA100000Rows09344_09408 :=
  screenA100000Block09344_09376.append screenA100000Block09376_09408

def screenA100000Rows09408_09472 : List CellEndpoint := screenA100000Rows09408_09440++screenA100000Rows09440_09472
theorem screenA100000Block09408_09472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09408 screenA100000Boundary09472 screenA100000Rows09408_09472 :=
  screenA100000Block09408_09440.append screenA100000Block09440_09472

def screenA100000Rows09344_09472 : List CellEndpoint := screenA100000Rows09344_09408++screenA100000Rows09408_09472
theorem screenA100000Block09344_09472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09344 screenA100000Boundary09472 screenA100000Rows09344_09472 :=
  screenA100000Block09344_09408.append screenA100000Block09408_09472

def screenA100000Rows09216_09472 : List CellEndpoint := screenA100000Rows09216_09344++screenA100000Rows09344_09472
theorem screenA100000Block09216_09472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09216 screenA100000Boundary09472 screenA100000Rows09216_09472 :=
  screenA100000Block09216_09344.append screenA100000Block09344_09472

end V8.RealModel.ScreenGrid
