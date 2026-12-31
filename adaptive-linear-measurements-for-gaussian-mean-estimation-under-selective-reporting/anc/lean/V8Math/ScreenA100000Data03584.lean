import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data03584

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows03584_03616 : List CellEndpoint := screenExample100000Rows03584_03616

theorem screenA100000Block03584_03616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03584 screenA100000Boundary03616 screenA100000Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03584_03616.quantiles
  · exact screenExample100000Block03584_03616.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03616_03648 : List CellEndpoint := screenExample100000Rows03616_03648

theorem screenA100000Block03616_03648 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03616 screenA100000Boundary03648 screenA100000Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03616_03648.quantiles
  · exact screenExample100000Block03616_03648.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03648_03680 : List CellEndpoint := screenExample100000Rows03648_03680

theorem screenA100000Block03648_03680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03648 screenA100000Boundary03680 screenA100000Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03648_03680.quantiles
  · exact screenExample100000Block03648_03680.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03680_03712 : List CellEndpoint := screenExample100000Rows03680_03712

theorem screenA100000Block03680_03712 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03680 screenA100000Boundary03712 screenA100000Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03680_03712.quantiles
  · exact screenExample100000Block03680_03712.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03712_03744 : List CellEndpoint := screenExample100000Rows03712_03744

theorem screenA100000Block03712_03744 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03712 screenA100000Boundary03744 screenA100000Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03712_03744.quantiles
  · exact screenExample100000Block03712_03744.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03744_03776 : List CellEndpoint := screenExample100000Rows03744_03776

theorem screenA100000Block03744_03776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03744 screenA100000Boundary03776 screenA100000Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03744_03776.quantiles
  · exact screenExample100000Block03744_03776.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03776_03808 : List CellEndpoint := screenExample100000Rows03776_03808

theorem screenA100000Block03776_03808 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03776 screenA100000Boundary03808 screenA100000Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03776_03808.quantiles
  · exact screenExample100000Block03776_03808.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03808_03840 : List CellEndpoint := screenExample100000Rows03808_03840

theorem screenA100000Block03808_03840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03808 screenA100000Boundary03840 screenA100000Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03808_03840.quantiles
  · exact screenExample100000Block03808_03840.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03584_03648 : List CellEndpoint := screenA100000Rows03584_03616++screenA100000Rows03616_03648
theorem screenA100000Block03584_03648 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03584 screenA100000Boundary03648 screenA100000Rows03584_03648 :=
  screenA100000Block03584_03616.append screenA100000Block03616_03648

def screenA100000Rows03648_03712 : List CellEndpoint := screenA100000Rows03648_03680++screenA100000Rows03680_03712
theorem screenA100000Block03648_03712 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03648 screenA100000Boundary03712 screenA100000Rows03648_03712 :=
  screenA100000Block03648_03680.append screenA100000Block03680_03712

def screenA100000Rows03584_03712 : List CellEndpoint := screenA100000Rows03584_03648++screenA100000Rows03648_03712
theorem screenA100000Block03584_03712 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03584 screenA100000Boundary03712 screenA100000Rows03584_03712 :=
  screenA100000Block03584_03648.append screenA100000Block03648_03712

def screenA100000Rows03712_03776 : List CellEndpoint := screenA100000Rows03712_03744++screenA100000Rows03744_03776
theorem screenA100000Block03712_03776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03712 screenA100000Boundary03776 screenA100000Rows03712_03776 :=
  screenA100000Block03712_03744.append screenA100000Block03744_03776

def screenA100000Rows03776_03840 : List CellEndpoint := screenA100000Rows03776_03808++screenA100000Rows03808_03840
theorem screenA100000Block03776_03840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03776 screenA100000Boundary03840 screenA100000Rows03776_03840 :=
  screenA100000Block03776_03808.append screenA100000Block03808_03840

def screenA100000Rows03712_03840 : List CellEndpoint := screenA100000Rows03712_03776++screenA100000Rows03776_03840
theorem screenA100000Block03712_03840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03712 screenA100000Boundary03840 screenA100000Rows03712_03840 :=
  screenA100000Block03712_03776.append screenA100000Block03776_03840

def screenA100000Rows03584_03840 : List CellEndpoint := screenA100000Rows03584_03712++screenA100000Rows03712_03840
theorem screenA100000Block03584_03840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03584 screenA100000Boundary03840 screenA100000Rows03584_03840 :=
  screenA100000Block03584_03712.append screenA100000Block03712_03840

end V8.RealModel.ScreenGrid
