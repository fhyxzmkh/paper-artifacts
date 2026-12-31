import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data06400

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows06400_06432 : List CellEndpoint := screenExample100000Rows06400_06432

theorem screenA100000Block06400_06432 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06400 screenA100000Boundary06432 screenA100000Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06400_06432.quantiles
  · exact screenExample100000Block06400_06432.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06432_06464 : List CellEndpoint := screenExample100000Rows06432_06464

theorem screenA100000Block06432_06464 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06432 screenA100000Boundary06464 screenA100000Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06432_06464.quantiles
  · exact screenExample100000Block06432_06464.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06464_06496 : List CellEndpoint := screenExample100000Rows06464_06496

theorem screenA100000Block06464_06496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06464 screenA100000Boundary06496 screenA100000Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06464_06496.quantiles
  · exact screenExample100000Block06464_06496.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06496_06528 : List CellEndpoint := screenExample100000Rows06496_06528

theorem screenA100000Block06496_06528 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06496 screenA100000Boundary06528 screenA100000Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06496_06528.quantiles
  · exact screenExample100000Block06496_06528.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06528_06560 : List CellEndpoint := screenExample100000Rows06528_06560

theorem screenA100000Block06528_06560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06528 screenA100000Boundary06560 screenA100000Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06528_06560.quantiles
  · exact screenExample100000Block06528_06560.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06560_06592 : List CellEndpoint := screenExample100000Rows06560_06592

theorem screenA100000Block06560_06592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06560 screenA100000Boundary06592 screenA100000Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06560_06592.quantiles
  · exact screenExample100000Block06560_06592.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06592_06624 : List CellEndpoint := screenExample100000Rows06592_06624

theorem screenA100000Block06592_06624 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06592 screenA100000Boundary06624 screenA100000Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06592_06624.quantiles
  · exact screenExample100000Block06592_06624.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06624_06656 : List CellEndpoint := screenExample100000Rows06624_06656

theorem screenA100000Block06624_06656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06624 screenA100000Boundary06656 screenA100000Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06624_06656.quantiles
  · exact screenExample100000Block06624_06656.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06400_06464 : List CellEndpoint := screenA100000Rows06400_06432++screenA100000Rows06432_06464
theorem screenA100000Block06400_06464 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06400 screenA100000Boundary06464 screenA100000Rows06400_06464 :=
  screenA100000Block06400_06432.append screenA100000Block06432_06464

def screenA100000Rows06464_06528 : List CellEndpoint := screenA100000Rows06464_06496++screenA100000Rows06496_06528
theorem screenA100000Block06464_06528 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06464 screenA100000Boundary06528 screenA100000Rows06464_06528 :=
  screenA100000Block06464_06496.append screenA100000Block06496_06528

def screenA100000Rows06400_06528 : List CellEndpoint := screenA100000Rows06400_06464++screenA100000Rows06464_06528
theorem screenA100000Block06400_06528 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06400 screenA100000Boundary06528 screenA100000Rows06400_06528 :=
  screenA100000Block06400_06464.append screenA100000Block06464_06528

def screenA100000Rows06528_06592 : List CellEndpoint := screenA100000Rows06528_06560++screenA100000Rows06560_06592
theorem screenA100000Block06528_06592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06528 screenA100000Boundary06592 screenA100000Rows06528_06592 :=
  screenA100000Block06528_06560.append screenA100000Block06560_06592

def screenA100000Rows06592_06656 : List CellEndpoint := screenA100000Rows06592_06624++screenA100000Rows06624_06656
theorem screenA100000Block06592_06656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06592 screenA100000Boundary06656 screenA100000Rows06592_06656 :=
  screenA100000Block06592_06624.append screenA100000Block06624_06656

def screenA100000Rows06528_06656 : List CellEndpoint := screenA100000Rows06528_06592++screenA100000Rows06592_06656
theorem screenA100000Block06528_06656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06528 screenA100000Boundary06656 screenA100000Rows06528_06656 :=
  screenA100000Block06528_06592.append screenA100000Block06592_06656

def screenA100000Rows06400_06656 : List CellEndpoint := screenA100000Rows06400_06528++screenA100000Rows06528_06656
theorem screenA100000Block06400_06656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06400 screenA100000Boundary06656 screenA100000Rows06400_06656 :=
  screenA100000Block06400_06528.append screenA100000Block06528_06656

end V8.RealModel.ScreenGrid
