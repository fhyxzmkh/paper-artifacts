import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data03328

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows03328_03360 : List CellEndpoint := screenExample100000Rows03328_03360

theorem screenA100000Block03328_03360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03328 screenA100000Boundary03360 screenA100000Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03328_03360.quantiles
  · exact screenExample100000Block03328_03360.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03360_03392 : List CellEndpoint := screenExample100000Rows03360_03392

theorem screenA100000Block03360_03392 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03360 screenA100000Boundary03392 screenA100000Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03360_03392.quantiles
  · exact screenExample100000Block03360_03392.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03392_03424 : List CellEndpoint := screenExample100000Rows03392_03424

theorem screenA100000Block03392_03424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03392 screenA100000Boundary03424 screenA100000Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03392_03424.quantiles
  · exact screenExample100000Block03392_03424.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03424_03456 : List CellEndpoint := screenExample100000Rows03424_03456

theorem screenA100000Block03424_03456 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03424 screenA100000Boundary03456 screenA100000Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03424_03456.quantiles
  · exact screenExample100000Block03424_03456.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03456_03488 : List CellEndpoint := screenExample100000Rows03456_03488

theorem screenA100000Block03456_03488 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03456 screenA100000Boundary03488 screenA100000Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03456_03488.quantiles
  · exact screenExample100000Block03456_03488.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03488_03520 : List CellEndpoint := screenExample100000Rows03488_03520

theorem screenA100000Block03488_03520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03488 screenA100000Boundary03520 screenA100000Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03488_03520.quantiles
  · exact screenExample100000Block03488_03520.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03520_03552 : List CellEndpoint := screenExample100000Rows03520_03552

theorem screenA100000Block03520_03552 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03520 screenA100000Boundary03552 screenA100000Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03520_03552.quantiles
  · exact screenExample100000Block03520_03552.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03552_03584 : List CellEndpoint := screenExample100000Rows03552_03584

theorem screenA100000Block03552_03584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03552 screenA100000Boundary03584 screenA100000Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03552_03584.quantiles
  · exact screenExample100000Block03552_03584.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03328_03392 : List CellEndpoint := screenA100000Rows03328_03360++screenA100000Rows03360_03392
theorem screenA100000Block03328_03392 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03328 screenA100000Boundary03392 screenA100000Rows03328_03392 :=
  screenA100000Block03328_03360.append screenA100000Block03360_03392

def screenA100000Rows03392_03456 : List CellEndpoint := screenA100000Rows03392_03424++screenA100000Rows03424_03456
theorem screenA100000Block03392_03456 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03392 screenA100000Boundary03456 screenA100000Rows03392_03456 :=
  screenA100000Block03392_03424.append screenA100000Block03424_03456

def screenA100000Rows03328_03456 : List CellEndpoint := screenA100000Rows03328_03392++screenA100000Rows03392_03456
theorem screenA100000Block03328_03456 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03328 screenA100000Boundary03456 screenA100000Rows03328_03456 :=
  screenA100000Block03328_03392.append screenA100000Block03392_03456

def screenA100000Rows03456_03520 : List CellEndpoint := screenA100000Rows03456_03488++screenA100000Rows03488_03520
theorem screenA100000Block03456_03520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03456 screenA100000Boundary03520 screenA100000Rows03456_03520 :=
  screenA100000Block03456_03488.append screenA100000Block03488_03520

def screenA100000Rows03520_03584 : List CellEndpoint := screenA100000Rows03520_03552++screenA100000Rows03552_03584
theorem screenA100000Block03520_03584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03520 screenA100000Boundary03584 screenA100000Rows03520_03584 :=
  screenA100000Block03520_03552.append screenA100000Block03552_03584

def screenA100000Rows03456_03584 : List CellEndpoint := screenA100000Rows03456_03520++screenA100000Rows03520_03584
theorem screenA100000Block03456_03584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03456 screenA100000Boundary03584 screenA100000Rows03456_03584 :=
  screenA100000Block03456_03520.append screenA100000Block03520_03584

def screenA100000Rows03328_03584 : List CellEndpoint := screenA100000Rows03328_03456++screenA100000Rows03456_03584
theorem screenA100000Block03328_03584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03328 screenA100000Boundary03584 screenA100000Rows03328_03584 :=
  screenA100000Block03328_03456.append screenA100000Block03456_03584

end V8.RealModel.ScreenGrid
