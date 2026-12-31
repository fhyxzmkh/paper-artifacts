import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data07424

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows07424_07456 : List CellEndpoint := screenExample100000Rows07424_07456

theorem screenA100000Block07424_07456 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07424 screenA100000Boundary07456 screenA100000Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07424_07456.quantiles
  · exact screenExample100000Block07424_07456.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07456_07488 : List CellEndpoint := screenExample100000Rows07456_07488

theorem screenA100000Block07456_07488 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07456 screenA100000Boundary07488 screenA100000Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07456_07488.quantiles
  · exact screenExample100000Block07456_07488.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07488_07520 : List CellEndpoint := screenExample100000Rows07488_07520

theorem screenA100000Block07488_07520 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07488 screenA100000Boundary07520 screenA100000Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07488_07520.quantiles
  · exact screenExample100000Block07488_07520.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07520_07552 : List CellEndpoint := screenExample100000Rows07520_07552

theorem screenA100000Block07520_07552 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07520 screenA100000Boundary07552 screenA100000Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07520_07552.quantiles
  · exact screenExample100000Block07520_07552.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07552_07584 : List CellEndpoint := screenExample100000Rows07552_07584

theorem screenA100000Block07552_07584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07552 screenA100000Boundary07584 screenA100000Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07552_07584.quantiles
  · exact screenExample100000Block07552_07584.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07584_07616 : List CellEndpoint := screenExample100000Rows07584_07616

theorem screenA100000Block07584_07616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07584 screenA100000Boundary07616 screenA100000Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07584_07616.quantiles
  · exact screenExample100000Block07584_07616.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07616_07648 : List CellEndpoint := screenExample100000Rows07616_07648

theorem screenA100000Block07616_07648 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07616 screenA100000Boundary07648 screenA100000Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07616_07648.quantiles
  · exact screenExample100000Block07616_07648.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07648_07680 : List CellEndpoint := screenExample100000Rows07648_07680

theorem screenA100000Block07648_07680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07648 screenA100000Boundary07680 screenA100000Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07648_07680.quantiles
  · exact screenExample100000Block07648_07680.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07424_07488 : List CellEndpoint := screenA100000Rows07424_07456++screenA100000Rows07456_07488
theorem screenA100000Block07424_07488 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07424 screenA100000Boundary07488 screenA100000Rows07424_07488 :=
  screenA100000Block07424_07456.append screenA100000Block07456_07488

def screenA100000Rows07488_07552 : List CellEndpoint := screenA100000Rows07488_07520++screenA100000Rows07520_07552
theorem screenA100000Block07488_07552 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07488 screenA100000Boundary07552 screenA100000Rows07488_07552 :=
  screenA100000Block07488_07520.append screenA100000Block07520_07552

def screenA100000Rows07424_07552 : List CellEndpoint := screenA100000Rows07424_07488++screenA100000Rows07488_07552
theorem screenA100000Block07424_07552 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07424 screenA100000Boundary07552 screenA100000Rows07424_07552 :=
  screenA100000Block07424_07488.append screenA100000Block07488_07552

def screenA100000Rows07552_07616 : List CellEndpoint := screenA100000Rows07552_07584++screenA100000Rows07584_07616
theorem screenA100000Block07552_07616 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07552 screenA100000Boundary07616 screenA100000Rows07552_07616 :=
  screenA100000Block07552_07584.append screenA100000Block07584_07616

def screenA100000Rows07616_07680 : List CellEndpoint := screenA100000Rows07616_07648++screenA100000Rows07648_07680
theorem screenA100000Block07616_07680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07616 screenA100000Boundary07680 screenA100000Rows07616_07680 :=
  screenA100000Block07616_07648.append screenA100000Block07648_07680

def screenA100000Rows07552_07680 : List CellEndpoint := screenA100000Rows07552_07616++screenA100000Rows07616_07680
theorem screenA100000Block07552_07680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07552 screenA100000Boundary07680 screenA100000Rows07552_07680 :=
  screenA100000Block07552_07616.append screenA100000Block07616_07680

def screenA100000Rows07424_07680 : List CellEndpoint := screenA100000Rows07424_07552++screenA100000Rows07552_07680
theorem screenA100000Block07424_07680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07424 screenA100000Boundary07680 screenA100000Rows07424_07680 :=
  screenA100000Block07424_07552.append screenA100000Block07552_07680

end V8.RealModel.ScreenGrid
