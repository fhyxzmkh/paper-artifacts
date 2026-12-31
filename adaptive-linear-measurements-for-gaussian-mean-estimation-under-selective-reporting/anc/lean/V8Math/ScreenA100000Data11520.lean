import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data11520

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows11520_11552 : List CellEndpoint := screenExample100000Rows11520_11552

theorem screenA100000Block11520_11552 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11520 screenA100000Boundary11552 screenA100000Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11520_11552.quantiles
  · exact screenExample100000Block11520_11552.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11552_11584 : List CellEndpoint := screenExample100000Rows11552_11584

theorem screenA100000Block11552_11584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11552 screenA100000Boundary11584 screenA100000Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11552_11584.quantiles
  · exact screenExample100000Block11552_11584.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11584_11616 : List CellEndpoint := screenExample100000Rows11584_11616

theorem screenA100000Block11584_11616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11584 screenA100000Boundary11616 screenA100000Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11584_11616.quantiles
  · exact screenExample100000Block11584_11616.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11616_11648 : List CellEndpoint := screenExample100000Rows11616_11648

theorem screenA100000Block11616_11648 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11616 screenA100000Boundary11648 screenA100000Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11616_11648.quantiles
  · exact screenExample100000Block11616_11648.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11648_11680 : List CellEndpoint := screenExample100000Rows11648_11680

theorem screenA100000Block11648_11680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11648 screenA100000Boundary11680 screenA100000Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11648_11680.quantiles
  · exact screenExample100000Block11648_11680.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11680_11712 : List CellEndpoint := screenExample100000Rows11680_11712

theorem screenA100000Block11680_11712 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11680 screenA100000Boundary11712 screenA100000Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11680_11712.quantiles
  · exact screenExample100000Block11680_11712.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11712_11744 : List CellEndpoint := screenExample100000Rows11712_11744

theorem screenA100000Block11712_11744 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11712 screenA100000Boundary11744 screenA100000Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11712_11744.quantiles
  · exact screenExample100000Block11712_11744.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11744_11776 : List CellEndpoint := screenExample100000Rows11744_11776

theorem screenA100000Block11744_11776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11744 screenA100000Boundary11776 screenA100000Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11744_11776.quantiles
  · exact screenExample100000Block11744_11776.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11520_11584 : List CellEndpoint := screenA100000Rows11520_11552++screenA100000Rows11552_11584
theorem screenA100000Block11520_11584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11520 screenA100000Boundary11584 screenA100000Rows11520_11584 :=
  screenA100000Block11520_11552.append screenA100000Block11552_11584

def screenA100000Rows11584_11648 : List CellEndpoint := screenA100000Rows11584_11616++screenA100000Rows11616_11648
theorem screenA100000Block11584_11648 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11584 screenA100000Boundary11648 screenA100000Rows11584_11648 :=
  screenA100000Block11584_11616.append screenA100000Block11616_11648

def screenA100000Rows11520_11648 : List CellEndpoint := screenA100000Rows11520_11584++screenA100000Rows11584_11648
theorem screenA100000Block11520_11648 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11520 screenA100000Boundary11648 screenA100000Rows11520_11648 :=
  screenA100000Block11520_11584.append screenA100000Block11584_11648

def screenA100000Rows11648_11712 : List CellEndpoint := screenA100000Rows11648_11680++screenA100000Rows11680_11712
theorem screenA100000Block11648_11712 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11648 screenA100000Boundary11712 screenA100000Rows11648_11712 :=
  screenA100000Block11648_11680.append screenA100000Block11680_11712

def screenA100000Rows11712_11776 : List CellEndpoint := screenA100000Rows11712_11744++screenA100000Rows11744_11776
theorem screenA100000Block11712_11776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11712 screenA100000Boundary11776 screenA100000Rows11712_11776 :=
  screenA100000Block11712_11744.append screenA100000Block11744_11776

def screenA100000Rows11648_11776 : List CellEndpoint := screenA100000Rows11648_11712++screenA100000Rows11712_11776
theorem screenA100000Block11648_11776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11648 screenA100000Boundary11776 screenA100000Rows11648_11776 :=
  screenA100000Block11648_11712.append screenA100000Block11712_11776

def screenA100000Rows11520_11776 : List CellEndpoint := screenA100000Rows11520_11648++screenA100000Rows11648_11776
theorem screenA100000Block11520_11776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11520 screenA100000Boundary11776 screenA100000Rows11520_11776 :=
  screenA100000Block11520_11648.append screenA100000Block11648_11776

end V8.RealModel.ScreenGrid
