import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data15616

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows15616_15648 : List CellEndpoint := screenExample100000Rows15616_15648

theorem screenA100000Block15616_15648 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15616 screenA100000Boundary15648 screenA100000Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15616_15648.quantiles
  · exact screenExample100000Block15616_15648.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15648_15680 : List CellEndpoint := screenExample100000Rows15648_15680

theorem screenA100000Block15648_15680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15648 screenA100000Boundary15680 screenA100000Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15648_15680.quantiles
  · exact screenExample100000Block15648_15680.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15680_15712 : List CellEndpoint := screenExample100000Rows15680_15712

theorem screenA100000Block15680_15712 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15680 screenA100000Boundary15712 screenA100000Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15680_15712.quantiles
  · exact screenExample100000Block15680_15712.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15712_15744 : List CellEndpoint := screenExample100000Rows15712_15744

theorem screenA100000Block15712_15744 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15712 screenA100000Boundary15744 screenA100000Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15712_15744.quantiles
  · exact screenExample100000Block15712_15744.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15744_15776 : List CellEndpoint := screenExample100000Rows15744_15776

theorem screenA100000Block15744_15776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15744 screenA100000Boundary15776 screenA100000Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15744_15776.quantiles
  · exact screenExample100000Block15744_15776.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15776_15808 : List CellEndpoint := screenExample100000Rows15776_15808

theorem screenA100000Block15776_15808 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15776 screenA100000Boundary15808 screenA100000Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15776_15808.quantiles
  · exact screenExample100000Block15776_15808.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15808_15840 : List CellEndpoint := screenExample100000Rows15808_15840

theorem screenA100000Block15808_15840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15808 screenA100000Boundary15840 screenA100000Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15808_15840.quantiles
  · exact screenExample100000Block15808_15840.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15840_15872 : List CellEndpoint := screenExample100000Rows15840_15872

theorem screenA100000Block15840_15872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15840 screenA100000Boundary15872 screenA100000Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15840_15872.quantiles
  · exact screenExample100000Block15840_15872.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15616_15680 : List CellEndpoint := screenA100000Rows15616_15648++screenA100000Rows15648_15680
theorem screenA100000Block15616_15680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15616 screenA100000Boundary15680 screenA100000Rows15616_15680 :=
  screenA100000Block15616_15648.append screenA100000Block15648_15680

def screenA100000Rows15680_15744 : List CellEndpoint := screenA100000Rows15680_15712++screenA100000Rows15712_15744
theorem screenA100000Block15680_15744 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15680 screenA100000Boundary15744 screenA100000Rows15680_15744 :=
  screenA100000Block15680_15712.append screenA100000Block15712_15744

def screenA100000Rows15616_15744 : List CellEndpoint := screenA100000Rows15616_15680++screenA100000Rows15680_15744
theorem screenA100000Block15616_15744 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15616 screenA100000Boundary15744 screenA100000Rows15616_15744 :=
  screenA100000Block15616_15680.append screenA100000Block15680_15744

def screenA100000Rows15744_15808 : List CellEndpoint := screenA100000Rows15744_15776++screenA100000Rows15776_15808
theorem screenA100000Block15744_15808 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15744 screenA100000Boundary15808 screenA100000Rows15744_15808 :=
  screenA100000Block15744_15776.append screenA100000Block15776_15808

def screenA100000Rows15808_15872 : List CellEndpoint := screenA100000Rows15808_15840++screenA100000Rows15840_15872
theorem screenA100000Block15808_15872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15808 screenA100000Boundary15872 screenA100000Rows15808_15872 :=
  screenA100000Block15808_15840.append screenA100000Block15840_15872

def screenA100000Rows15744_15872 : List CellEndpoint := screenA100000Rows15744_15808++screenA100000Rows15808_15872
theorem screenA100000Block15744_15872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15744 screenA100000Boundary15872 screenA100000Rows15744_15872 :=
  screenA100000Block15744_15808.append screenA100000Block15808_15872

def screenA100000Rows15616_15872 : List CellEndpoint := screenA100000Rows15616_15744++screenA100000Rows15744_15872
theorem screenA100000Block15616_15872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15616 screenA100000Boundary15872 screenA100000Rows15616_15872 :=
  screenA100000Block15616_15744.append screenA100000Block15744_15872

end V8.RealModel.ScreenGrid
