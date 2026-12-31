import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows15360_15392 : List CellEndpoint := screenExample100000Rows15360_15392

theorem screenA100000Block15360_15392 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15360 screenA100000Boundary15392 screenA100000Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15360_15392.quantiles
  · exact screenExample100000Block15360_15392.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15392_15424 : List CellEndpoint := screenExample100000Rows15392_15424

theorem screenA100000Block15392_15424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15392 screenA100000Boundary15424 screenA100000Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15392_15424.quantiles
  · exact screenExample100000Block15392_15424.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15424_15456 : List CellEndpoint := screenExample100000Rows15424_15456

theorem screenA100000Block15424_15456 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15424 screenA100000Boundary15456 screenA100000Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15424_15456.quantiles
  · exact screenExample100000Block15424_15456.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15456_15488 : List CellEndpoint := screenExample100000Rows15456_15488

theorem screenA100000Block15456_15488 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15456 screenA100000Boundary15488 screenA100000Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15456_15488.quantiles
  · exact screenExample100000Block15456_15488.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15488_15520 : List CellEndpoint := screenExample100000Rows15488_15520

theorem screenA100000Block15488_15520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15488 screenA100000Boundary15520 screenA100000Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15488_15520.quantiles
  · exact screenExample100000Block15488_15520.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15520_15552 : List CellEndpoint := screenExample100000Rows15520_15552

theorem screenA100000Block15520_15552 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15520 screenA100000Boundary15552 screenA100000Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15520_15552.quantiles
  · exact screenExample100000Block15520_15552.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15552_15584 : List CellEndpoint := screenExample100000Rows15552_15584

theorem screenA100000Block15552_15584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15552 screenA100000Boundary15584 screenA100000Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15552_15584.quantiles
  · exact screenExample100000Block15552_15584.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15584_15616 : List CellEndpoint := screenExample100000Rows15584_15616

theorem screenA100000Block15584_15616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15584 screenA100000Boundary15616 screenA100000Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15584_15616.quantiles
  · exact screenExample100000Block15584_15616.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15360_15424 : List CellEndpoint := screenA100000Rows15360_15392++screenA100000Rows15392_15424
theorem screenA100000Block15360_15424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15360 screenA100000Boundary15424 screenA100000Rows15360_15424 :=
  screenA100000Block15360_15392.append screenA100000Block15392_15424

def screenA100000Rows15424_15488 : List CellEndpoint := screenA100000Rows15424_15456++screenA100000Rows15456_15488
theorem screenA100000Block15424_15488 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15424 screenA100000Boundary15488 screenA100000Rows15424_15488 :=
  screenA100000Block15424_15456.append screenA100000Block15456_15488

def screenA100000Rows15360_15488 : List CellEndpoint := screenA100000Rows15360_15424++screenA100000Rows15424_15488
theorem screenA100000Block15360_15488 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15360 screenA100000Boundary15488 screenA100000Rows15360_15488 :=
  screenA100000Block15360_15424.append screenA100000Block15424_15488

def screenA100000Rows15488_15552 : List CellEndpoint := screenA100000Rows15488_15520++screenA100000Rows15520_15552
theorem screenA100000Block15488_15552 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15488 screenA100000Boundary15552 screenA100000Rows15488_15552 :=
  screenA100000Block15488_15520.append screenA100000Block15520_15552

def screenA100000Rows15552_15616 : List CellEndpoint := screenA100000Rows15552_15584++screenA100000Rows15584_15616
theorem screenA100000Block15552_15616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15552 screenA100000Boundary15616 screenA100000Rows15552_15616 :=
  screenA100000Block15552_15584.append screenA100000Block15584_15616

def screenA100000Rows15488_15616 : List CellEndpoint := screenA100000Rows15488_15552++screenA100000Rows15552_15616
theorem screenA100000Block15488_15616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15488 screenA100000Boundary15616 screenA100000Rows15488_15616 :=
  screenA100000Block15488_15552.append screenA100000Block15552_15616

def screenA100000Rows15360_15616 : List CellEndpoint := screenA100000Rows15360_15488++screenA100000Rows15488_15616
theorem screenA100000Block15360_15616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15360 screenA100000Boundary15616 screenA100000Rows15360_15616 :=
  screenA100000Block15360_15488.append screenA100000Block15488_15616

end V8.RealModel.ScreenGrid
