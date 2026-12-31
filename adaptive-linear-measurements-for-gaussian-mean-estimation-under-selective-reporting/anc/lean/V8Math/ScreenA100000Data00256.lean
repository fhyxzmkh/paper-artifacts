import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data00256

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows00256_00288 : List CellEndpoint := screenExample100000Rows00256_00288

theorem screenA100000Block00256_00288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00256 screenA100000Boundary00288 screenA100000Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00256_00288.quantiles
  · exact screenExample100000Block00256_00288.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00288_00320 : List CellEndpoint := screenExample100000Rows00288_00320

theorem screenA100000Block00288_00320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00288 screenA100000Boundary00320 screenA100000Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00288_00320.quantiles
  · exact screenExample100000Block00288_00320.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00320_00352 : List CellEndpoint := screenExample100000Rows00320_00352

theorem screenA100000Block00320_00352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00320 screenA100000Boundary00352 screenA100000Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00320_00352.quantiles
  · exact screenExample100000Block00320_00352.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00352_00384 : List CellEndpoint := screenExample100000Rows00352_00384

theorem screenA100000Block00352_00384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00352 screenA100000Boundary00384 screenA100000Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00352_00384.quantiles
  · exact screenExample100000Block00352_00384.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00384_00416 : List CellEndpoint := screenExample100000Rows00384_00416

theorem screenA100000Block00384_00416 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00384 screenA100000Boundary00416 screenA100000Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00384_00416.quantiles
  · exact screenExample100000Block00384_00416.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00416_00448 : List CellEndpoint := screenExample100000Rows00416_00448

theorem screenA100000Block00416_00448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00416 screenA100000Boundary00448 screenA100000Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00416_00448.quantiles
  · exact screenExample100000Block00416_00448.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00448_00480 : List CellEndpoint := screenExample100000Rows00448_00480

theorem screenA100000Block00448_00480 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00448 screenA100000Boundary00480 screenA100000Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00448_00480.quantiles
  · exact screenExample100000Block00448_00480.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00480_00512 : List CellEndpoint := screenExample100000Rows00480_00512

theorem screenA100000Block00480_00512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00480 screenA100000Boundary00512 screenA100000Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00480_00512.quantiles
  · exact screenExample100000Block00480_00512.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00256_00320 : List CellEndpoint := screenA100000Rows00256_00288++screenA100000Rows00288_00320
theorem screenA100000Block00256_00320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00256 screenA100000Boundary00320 screenA100000Rows00256_00320 :=
  screenA100000Block00256_00288.append screenA100000Block00288_00320

def screenA100000Rows00320_00384 : List CellEndpoint := screenA100000Rows00320_00352++screenA100000Rows00352_00384
theorem screenA100000Block00320_00384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00320 screenA100000Boundary00384 screenA100000Rows00320_00384 :=
  screenA100000Block00320_00352.append screenA100000Block00352_00384

def screenA100000Rows00256_00384 : List CellEndpoint := screenA100000Rows00256_00320++screenA100000Rows00320_00384
theorem screenA100000Block00256_00384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00256 screenA100000Boundary00384 screenA100000Rows00256_00384 :=
  screenA100000Block00256_00320.append screenA100000Block00320_00384

def screenA100000Rows00384_00448 : List CellEndpoint := screenA100000Rows00384_00416++screenA100000Rows00416_00448
theorem screenA100000Block00384_00448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00384 screenA100000Boundary00448 screenA100000Rows00384_00448 :=
  screenA100000Block00384_00416.append screenA100000Block00416_00448

def screenA100000Rows00448_00512 : List CellEndpoint := screenA100000Rows00448_00480++screenA100000Rows00480_00512
theorem screenA100000Block00448_00512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00448 screenA100000Boundary00512 screenA100000Rows00448_00512 :=
  screenA100000Block00448_00480.append screenA100000Block00480_00512

def screenA100000Rows00384_00512 : List CellEndpoint := screenA100000Rows00384_00448++screenA100000Rows00448_00512
theorem screenA100000Block00384_00512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00384 screenA100000Boundary00512 screenA100000Rows00384_00512 :=
  screenA100000Block00384_00448.append screenA100000Block00448_00512

def screenA100000Rows00256_00512 : List CellEndpoint := screenA100000Rows00256_00384++screenA100000Rows00384_00512
theorem screenA100000Block00256_00512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00256 screenA100000Boundary00512 screenA100000Rows00256_00512 :=
  screenA100000Block00256_00384.append screenA100000Block00384_00512

end V8.RealModel.ScreenGrid
