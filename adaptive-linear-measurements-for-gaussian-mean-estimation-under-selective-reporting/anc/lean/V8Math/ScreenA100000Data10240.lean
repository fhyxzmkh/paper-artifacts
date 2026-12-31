import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data10240

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows10240_10272 : List CellEndpoint := screenExample100000Rows10240_10272

theorem screenA100000Block10240_10272 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10240 screenA100000Boundary10272 screenA100000Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10240_10272.quantiles
  · exact screenExample100000Block10240_10272.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10272_10304 : List CellEndpoint := screenExample100000Rows10272_10304

theorem screenA100000Block10272_10304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10272 screenA100000Boundary10304 screenA100000Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10272_10304.quantiles
  · exact screenExample100000Block10272_10304.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10304_10336 : List CellEndpoint := screenExample100000Rows10304_10336

theorem screenA100000Block10304_10336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10304 screenA100000Boundary10336 screenA100000Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10304_10336.quantiles
  · exact screenExample100000Block10304_10336.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10336_10368 : List CellEndpoint := screenExample100000Rows10336_10368

theorem screenA100000Block10336_10368 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10336 screenA100000Boundary10368 screenA100000Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10336_10368.quantiles
  · exact screenExample100000Block10336_10368.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10368_10400 : List CellEndpoint := screenExample100000Rows10368_10400

theorem screenA100000Block10368_10400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10368 screenA100000Boundary10400 screenA100000Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10368_10400.quantiles
  · exact screenExample100000Block10368_10400.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10400_10432 : List CellEndpoint := screenExample100000Rows10400_10432

theorem screenA100000Block10400_10432 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10400 screenA100000Boundary10432 screenA100000Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10400_10432.quantiles
  · exact screenExample100000Block10400_10432.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10432_10464 : List CellEndpoint := screenExample100000Rows10432_10464

theorem screenA100000Block10432_10464 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10432 screenA100000Boundary10464 screenA100000Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10432_10464.quantiles
  · exact screenExample100000Block10432_10464.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10464_10496 : List CellEndpoint := screenExample100000Rows10464_10496

theorem screenA100000Block10464_10496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10464 screenA100000Boundary10496 screenA100000Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10464_10496.quantiles
  · exact screenExample100000Block10464_10496.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10240_10304 : List CellEndpoint := screenA100000Rows10240_10272++screenA100000Rows10272_10304
theorem screenA100000Block10240_10304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10240 screenA100000Boundary10304 screenA100000Rows10240_10304 :=
  screenA100000Block10240_10272.append screenA100000Block10272_10304

def screenA100000Rows10304_10368 : List CellEndpoint := screenA100000Rows10304_10336++screenA100000Rows10336_10368
theorem screenA100000Block10304_10368 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10304 screenA100000Boundary10368 screenA100000Rows10304_10368 :=
  screenA100000Block10304_10336.append screenA100000Block10336_10368

def screenA100000Rows10240_10368 : List CellEndpoint := screenA100000Rows10240_10304++screenA100000Rows10304_10368
theorem screenA100000Block10240_10368 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10240 screenA100000Boundary10368 screenA100000Rows10240_10368 :=
  screenA100000Block10240_10304.append screenA100000Block10304_10368

def screenA100000Rows10368_10432 : List CellEndpoint := screenA100000Rows10368_10400++screenA100000Rows10400_10432
theorem screenA100000Block10368_10432 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10368 screenA100000Boundary10432 screenA100000Rows10368_10432 :=
  screenA100000Block10368_10400.append screenA100000Block10400_10432

def screenA100000Rows10432_10496 : List CellEndpoint := screenA100000Rows10432_10464++screenA100000Rows10464_10496
theorem screenA100000Block10432_10496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10432 screenA100000Boundary10496 screenA100000Rows10432_10496 :=
  screenA100000Block10432_10464.append screenA100000Block10464_10496

def screenA100000Rows10368_10496 : List CellEndpoint := screenA100000Rows10368_10432++screenA100000Rows10432_10496
theorem screenA100000Block10368_10496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10368 screenA100000Boundary10496 screenA100000Rows10368_10496 :=
  screenA100000Block10368_10432.append screenA100000Block10432_10496

def screenA100000Rows10240_10496 : List CellEndpoint := screenA100000Rows10240_10368++screenA100000Rows10368_10496
theorem screenA100000Block10240_10496 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10240 screenA100000Boundary10496 screenA100000Rows10240_10496 :=
  screenA100000Block10240_10368.append screenA100000Block10368_10496

end V8.RealModel.ScreenGrid
