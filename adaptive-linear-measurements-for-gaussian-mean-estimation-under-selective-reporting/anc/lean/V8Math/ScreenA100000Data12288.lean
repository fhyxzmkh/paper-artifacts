import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data12288

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows12288_12320 : List CellEndpoint := screenExample100000Rows12288_12320

theorem screenA100000Block12288_12320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary12320 screenA100000Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12288_12320.quantiles
  · exact screenExample100000Block12288_12320.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12320_12352 : List CellEndpoint := screenExample100000Rows12320_12352

theorem screenA100000Block12320_12352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12320 screenA100000Boundary12352 screenA100000Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12320_12352.quantiles
  · exact screenExample100000Block12320_12352.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12352_12384 : List CellEndpoint := screenExample100000Rows12352_12384

theorem screenA100000Block12352_12384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12352 screenA100000Boundary12384 screenA100000Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12352_12384.quantiles
  · exact screenExample100000Block12352_12384.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12384_12416 : List CellEndpoint := screenExample100000Rows12384_12416

theorem screenA100000Block12384_12416 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12384 screenA100000Boundary12416 screenA100000Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12384_12416.quantiles
  · exact screenExample100000Block12384_12416.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12416_12448 : List CellEndpoint := screenExample100000Rows12416_12448

theorem screenA100000Block12416_12448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12416 screenA100000Boundary12448 screenA100000Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12416_12448.quantiles
  · exact screenExample100000Block12416_12448.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12448_12480 : List CellEndpoint := screenExample100000Rows12448_12480

theorem screenA100000Block12448_12480 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12448 screenA100000Boundary12480 screenA100000Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12448_12480.quantiles
  · exact screenExample100000Block12448_12480.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12480_12512 : List CellEndpoint := screenExample100000Rows12480_12512

theorem screenA100000Block12480_12512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12480 screenA100000Boundary12512 screenA100000Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12480_12512.quantiles
  · exact screenExample100000Block12480_12512.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12512_12544 : List CellEndpoint := screenExample100000Rows12512_12544

theorem screenA100000Block12512_12544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12512 screenA100000Boundary12544 screenA100000Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12512_12544.quantiles
  · exact screenExample100000Block12512_12544.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12288_12352 : List CellEndpoint := screenA100000Rows12288_12320++screenA100000Rows12320_12352
theorem screenA100000Block12288_12352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary12352 screenA100000Rows12288_12352 :=
  screenA100000Block12288_12320.append screenA100000Block12320_12352

def screenA100000Rows12352_12416 : List CellEndpoint := screenA100000Rows12352_12384++screenA100000Rows12384_12416
theorem screenA100000Block12352_12416 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12352 screenA100000Boundary12416 screenA100000Rows12352_12416 :=
  screenA100000Block12352_12384.append screenA100000Block12384_12416

def screenA100000Rows12288_12416 : List CellEndpoint := screenA100000Rows12288_12352++screenA100000Rows12352_12416
theorem screenA100000Block12288_12416 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary12416 screenA100000Rows12288_12416 :=
  screenA100000Block12288_12352.append screenA100000Block12352_12416

def screenA100000Rows12416_12480 : List CellEndpoint := screenA100000Rows12416_12448++screenA100000Rows12448_12480
theorem screenA100000Block12416_12480 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12416 screenA100000Boundary12480 screenA100000Rows12416_12480 :=
  screenA100000Block12416_12448.append screenA100000Block12448_12480

def screenA100000Rows12480_12544 : List CellEndpoint := screenA100000Rows12480_12512++screenA100000Rows12512_12544
theorem screenA100000Block12480_12544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12480 screenA100000Boundary12544 screenA100000Rows12480_12544 :=
  screenA100000Block12480_12512.append screenA100000Block12512_12544

def screenA100000Rows12416_12544 : List CellEndpoint := screenA100000Rows12416_12480++screenA100000Rows12480_12544
theorem screenA100000Block12416_12544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12416 screenA100000Boundary12544 screenA100000Rows12416_12544 :=
  screenA100000Block12416_12480.append screenA100000Block12480_12544

def screenA100000Rows12288_12544 : List CellEndpoint := screenA100000Rows12288_12416++screenA100000Rows12416_12544
theorem screenA100000Block12288_12544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary12544 screenA100000Rows12288_12544 :=
  screenA100000Block12288_12416.append screenA100000Block12416_12544

end V8.RealModel.ScreenGrid
