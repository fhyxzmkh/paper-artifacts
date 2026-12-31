import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data08192

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows08192_08224 : List CellEndpoint := screenExample100000Rows08192_08224

theorem screenA100000Block08192_08224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary08224 screenA100000Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08192_08224.quantiles
  · exact screenExample100000Block08192_08224.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08224_08256 : List CellEndpoint := screenExample100000Rows08224_08256

theorem screenA100000Block08224_08256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08224 screenA100000Boundary08256 screenA100000Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08224_08256.quantiles
  · exact screenExample100000Block08224_08256.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08256_08288 : List CellEndpoint := screenExample100000Rows08256_08288

theorem screenA100000Block08256_08288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08256 screenA100000Boundary08288 screenA100000Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08256_08288.quantiles
  · exact screenExample100000Block08256_08288.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08288_08320 : List CellEndpoint := screenExample100000Rows08288_08320

theorem screenA100000Block08288_08320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08288 screenA100000Boundary08320 screenA100000Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08288_08320.quantiles
  · exact screenExample100000Block08288_08320.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08320_08352 : List CellEndpoint := screenExample100000Rows08320_08352

theorem screenA100000Block08320_08352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08320 screenA100000Boundary08352 screenA100000Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08320_08352.quantiles
  · exact screenExample100000Block08320_08352.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08352_08384 : List CellEndpoint := screenExample100000Rows08352_08384

theorem screenA100000Block08352_08384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08352 screenA100000Boundary08384 screenA100000Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08352_08384.quantiles
  · exact screenExample100000Block08352_08384.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08384_08416 : List CellEndpoint := screenExample100000Rows08384_08416

theorem screenA100000Block08384_08416 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08384 screenA100000Boundary08416 screenA100000Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08384_08416.quantiles
  · exact screenExample100000Block08384_08416.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08416_08448 : List CellEndpoint := screenExample100000Rows08416_08448

theorem screenA100000Block08416_08448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08416 screenA100000Boundary08448 screenA100000Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08416_08448.quantiles
  · exact screenExample100000Block08416_08448.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08192_08256 : List CellEndpoint := screenA100000Rows08192_08224++screenA100000Rows08224_08256
theorem screenA100000Block08192_08256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary08256 screenA100000Rows08192_08256 :=
  screenA100000Block08192_08224.append screenA100000Block08224_08256

def screenA100000Rows08256_08320 : List CellEndpoint := screenA100000Rows08256_08288++screenA100000Rows08288_08320
theorem screenA100000Block08256_08320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08256 screenA100000Boundary08320 screenA100000Rows08256_08320 :=
  screenA100000Block08256_08288.append screenA100000Block08288_08320

def screenA100000Rows08192_08320 : List CellEndpoint := screenA100000Rows08192_08256++screenA100000Rows08256_08320
theorem screenA100000Block08192_08320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary08320 screenA100000Rows08192_08320 :=
  screenA100000Block08192_08256.append screenA100000Block08256_08320

def screenA100000Rows08320_08384 : List CellEndpoint := screenA100000Rows08320_08352++screenA100000Rows08352_08384
theorem screenA100000Block08320_08384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08320 screenA100000Boundary08384 screenA100000Rows08320_08384 :=
  screenA100000Block08320_08352.append screenA100000Block08352_08384

def screenA100000Rows08384_08448 : List CellEndpoint := screenA100000Rows08384_08416++screenA100000Rows08416_08448
theorem screenA100000Block08384_08448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08384 screenA100000Boundary08448 screenA100000Rows08384_08448 :=
  screenA100000Block08384_08416.append screenA100000Block08416_08448

def screenA100000Rows08320_08448 : List CellEndpoint := screenA100000Rows08320_08384++screenA100000Rows08384_08448
theorem screenA100000Block08320_08448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08320 screenA100000Boundary08448 screenA100000Rows08320_08448 :=
  screenA100000Block08320_08384.append screenA100000Block08384_08448

def screenA100000Rows08192_08448 : List CellEndpoint := screenA100000Rows08192_08320++screenA100000Rows08320_08448
theorem screenA100000Block08192_08448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary08448 screenA100000Rows08192_08448 :=
  screenA100000Block08192_08320.append screenA100000Block08320_08448

end V8.RealModel.ScreenGrid
