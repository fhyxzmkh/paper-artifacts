import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data14336

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows14336_14368 : List CellEndpoint := screenExample100000Rows14336_14368

theorem screenA100000Block14336_14368 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14336 screenA100000Boundary14368 screenA100000Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14336_14368.quantiles
  · exact screenExample100000Block14336_14368.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14368_14400 : List CellEndpoint := screenExample100000Rows14368_14400

theorem screenA100000Block14368_14400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14368 screenA100000Boundary14400 screenA100000Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14368_14400.quantiles
  · exact screenExample100000Block14368_14400.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14400_14432 : List CellEndpoint := screenExample100000Rows14400_14432

theorem screenA100000Block14400_14432 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14400 screenA100000Boundary14432 screenA100000Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14400_14432.quantiles
  · exact screenExample100000Block14400_14432.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14432_14464 : List CellEndpoint := screenExample100000Rows14432_14464

theorem screenA100000Block14432_14464 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14432 screenA100000Boundary14464 screenA100000Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14432_14464.quantiles
  · exact screenExample100000Block14432_14464.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14464_14496 : List CellEndpoint := screenExample100000Rows14464_14496

theorem screenA100000Block14464_14496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14464 screenA100000Boundary14496 screenA100000Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14464_14496.quantiles
  · exact screenExample100000Block14464_14496.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14496_14528 : List CellEndpoint := screenExample100000Rows14496_14528

theorem screenA100000Block14496_14528 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14496 screenA100000Boundary14528 screenA100000Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14496_14528.quantiles
  · exact screenExample100000Block14496_14528.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14528_14560 : List CellEndpoint := screenExample100000Rows14528_14560

theorem screenA100000Block14528_14560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14528 screenA100000Boundary14560 screenA100000Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14528_14560.quantiles
  · exact screenExample100000Block14528_14560.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14560_14592 : List CellEndpoint := screenExample100000Rows14560_14592

theorem screenA100000Block14560_14592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14560 screenA100000Boundary14592 screenA100000Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14560_14592.quantiles
  · exact screenExample100000Block14560_14592.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14336_14400 : List CellEndpoint := screenA100000Rows14336_14368++screenA100000Rows14368_14400
theorem screenA100000Block14336_14400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14336 screenA100000Boundary14400 screenA100000Rows14336_14400 :=
  screenA100000Block14336_14368.append screenA100000Block14368_14400

def screenA100000Rows14400_14464 : List CellEndpoint := screenA100000Rows14400_14432++screenA100000Rows14432_14464
theorem screenA100000Block14400_14464 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14400 screenA100000Boundary14464 screenA100000Rows14400_14464 :=
  screenA100000Block14400_14432.append screenA100000Block14432_14464

def screenA100000Rows14336_14464 : List CellEndpoint := screenA100000Rows14336_14400++screenA100000Rows14400_14464
theorem screenA100000Block14336_14464 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14336 screenA100000Boundary14464 screenA100000Rows14336_14464 :=
  screenA100000Block14336_14400.append screenA100000Block14400_14464

def screenA100000Rows14464_14528 : List CellEndpoint := screenA100000Rows14464_14496++screenA100000Rows14496_14528
theorem screenA100000Block14464_14528 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14464 screenA100000Boundary14528 screenA100000Rows14464_14528 :=
  screenA100000Block14464_14496.append screenA100000Block14496_14528

def screenA100000Rows14528_14592 : List CellEndpoint := screenA100000Rows14528_14560++screenA100000Rows14560_14592
theorem screenA100000Block14528_14592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14528 screenA100000Boundary14592 screenA100000Rows14528_14592 :=
  screenA100000Block14528_14560.append screenA100000Block14560_14592

def screenA100000Rows14464_14592 : List CellEndpoint := screenA100000Rows14464_14528++screenA100000Rows14528_14592
theorem screenA100000Block14464_14592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14464 screenA100000Boundary14592 screenA100000Rows14464_14592 :=
  screenA100000Block14464_14528.append screenA100000Block14528_14592

def screenA100000Rows14336_14592 : List CellEndpoint := screenA100000Rows14336_14464++screenA100000Rows14464_14592
theorem screenA100000Block14336_14592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14336 screenA100000Boundary14592 screenA100000Rows14336_14592 :=
  screenA100000Block14336_14464.append screenA100000Block14464_14592

end V8.RealModel.ScreenGrid
