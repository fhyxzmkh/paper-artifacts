import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data04352

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows04352_04384 : List CellEndpoint := screenExample100000Rows04352_04384

theorem screenA100000Block04352_04384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04352 screenA100000Boundary04384 screenA100000Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04352_04384.quantiles
  · exact screenExample100000Block04352_04384.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04384_04416 : List CellEndpoint := screenExample100000Rows04384_04416

theorem screenA100000Block04384_04416 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04384 screenA100000Boundary04416 screenA100000Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04384_04416.quantiles
  · exact screenExample100000Block04384_04416.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04416_04448 : List CellEndpoint := screenExample100000Rows04416_04448

theorem screenA100000Block04416_04448 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04416 screenA100000Boundary04448 screenA100000Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04416_04448.quantiles
  · exact screenExample100000Block04416_04448.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04448_04480 : List CellEndpoint := screenExample100000Rows04448_04480

theorem screenA100000Block04448_04480 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04448 screenA100000Boundary04480 screenA100000Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04448_04480.quantiles
  · exact screenExample100000Block04448_04480.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04480_04512 : List CellEndpoint := screenExample100000Rows04480_04512

theorem screenA100000Block04480_04512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04480 screenA100000Boundary04512 screenA100000Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04480_04512.quantiles
  · exact screenExample100000Block04480_04512.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04512_04544 : List CellEndpoint := screenExample100000Rows04512_04544

theorem screenA100000Block04512_04544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04512 screenA100000Boundary04544 screenA100000Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04512_04544.quantiles
  · exact screenExample100000Block04512_04544.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04544_04576 : List CellEndpoint := screenExample100000Rows04544_04576

theorem screenA100000Block04544_04576 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04544 screenA100000Boundary04576 screenA100000Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04544_04576.quantiles
  · exact screenExample100000Block04544_04576.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04576_04608 : List CellEndpoint := screenExample100000Rows04576_04608

theorem screenA100000Block04576_04608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04576 screenA100000Boundary04608 screenA100000Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04576_04608.quantiles
  · exact screenExample100000Block04576_04608.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04352_04416 : List CellEndpoint := screenA100000Rows04352_04384++screenA100000Rows04384_04416
theorem screenA100000Block04352_04416 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04352 screenA100000Boundary04416 screenA100000Rows04352_04416 :=
  screenA100000Block04352_04384.append screenA100000Block04384_04416

def screenA100000Rows04416_04480 : List CellEndpoint := screenA100000Rows04416_04448++screenA100000Rows04448_04480
theorem screenA100000Block04416_04480 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04416 screenA100000Boundary04480 screenA100000Rows04416_04480 :=
  screenA100000Block04416_04448.append screenA100000Block04448_04480

def screenA100000Rows04352_04480 : List CellEndpoint := screenA100000Rows04352_04416++screenA100000Rows04416_04480
theorem screenA100000Block04352_04480 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04352 screenA100000Boundary04480 screenA100000Rows04352_04480 :=
  screenA100000Block04352_04416.append screenA100000Block04416_04480

def screenA100000Rows04480_04544 : List CellEndpoint := screenA100000Rows04480_04512++screenA100000Rows04512_04544
theorem screenA100000Block04480_04544 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04480 screenA100000Boundary04544 screenA100000Rows04480_04544 :=
  screenA100000Block04480_04512.append screenA100000Block04512_04544

def screenA100000Rows04544_04608 : List CellEndpoint := screenA100000Rows04544_04576++screenA100000Rows04576_04608
theorem screenA100000Block04544_04608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04544 screenA100000Boundary04608 screenA100000Rows04544_04608 :=
  screenA100000Block04544_04576.append screenA100000Block04576_04608

def screenA100000Rows04480_04608 : List CellEndpoint := screenA100000Rows04480_04544++screenA100000Rows04544_04608
theorem screenA100000Block04480_04608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04480 screenA100000Boundary04608 screenA100000Rows04480_04608 :=
  screenA100000Block04480_04544.append screenA100000Block04544_04608

def screenA100000Rows04352_04608 : List CellEndpoint := screenA100000Rows04352_04480++screenA100000Rows04480_04608
theorem screenA100000Block04352_04608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04352 screenA100000Boundary04608 screenA100000Rows04352_04608 :=
  screenA100000Block04352_04480.append screenA100000Block04480_04608

end V8.RealModel.ScreenGrid
