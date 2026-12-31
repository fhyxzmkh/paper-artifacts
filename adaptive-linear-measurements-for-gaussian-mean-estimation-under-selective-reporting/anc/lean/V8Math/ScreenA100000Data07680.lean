import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data07680

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows07680_07712 : List CellEndpoint := screenExample100000Rows07680_07712

theorem screenA100000Block07680_07712 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07680 screenA100000Boundary07712 screenA100000Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07680_07712.quantiles
  · exact screenExample100000Block07680_07712.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07712_07744 : List CellEndpoint := screenExample100000Rows07712_07744

theorem screenA100000Block07712_07744 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07712 screenA100000Boundary07744 screenA100000Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07712_07744.quantiles
  · exact screenExample100000Block07712_07744.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07744_07776 : List CellEndpoint := screenExample100000Rows07744_07776

theorem screenA100000Block07744_07776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07744 screenA100000Boundary07776 screenA100000Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07744_07776.quantiles
  · exact screenExample100000Block07744_07776.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07776_07808 : List CellEndpoint := screenExample100000Rows07776_07808

theorem screenA100000Block07776_07808 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07776 screenA100000Boundary07808 screenA100000Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07776_07808.quantiles
  · exact screenExample100000Block07776_07808.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07808_07840 : List CellEndpoint := screenExample100000Rows07808_07840

theorem screenA100000Block07808_07840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07808 screenA100000Boundary07840 screenA100000Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07808_07840.quantiles
  · exact screenExample100000Block07808_07840.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07840_07872 : List CellEndpoint := screenExample100000Rows07840_07872

theorem screenA100000Block07840_07872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07840 screenA100000Boundary07872 screenA100000Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07840_07872.quantiles
  · exact screenExample100000Block07840_07872.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07872_07904 : List CellEndpoint := screenExample100000Rows07872_07904

theorem screenA100000Block07872_07904 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07872 screenA100000Boundary07904 screenA100000Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07872_07904.quantiles
  · exact screenExample100000Block07872_07904.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07904_07936 : List CellEndpoint := screenExample100000Rows07904_07936

theorem screenA100000Block07904_07936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07904 screenA100000Boundary07936 screenA100000Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07904_07936.quantiles
  · exact screenExample100000Block07904_07936.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07680_07744 : List CellEndpoint := screenA100000Rows07680_07712++screenA100000Rows07712_07744
theorem screenA100000Block07680_07744 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07680 screenA100000Boundary07744 screenA100000Rows07680_07744 :=
  screenA100000Block07680_07712.append screenA100000Block07712_07744

def screenA100000Rows07744_07808 : List CellEndpoint := screenA100000Rows07744_07776++screenA100000Rows07776_07808
theorem screenA100000Block07744_07808 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07744 screenA100000Boundary07808 screenA100000Rows07744_07808 :=
  screenA100000Block07744_07776.append screenA100000Block07776_07808

def screenA100000Rows07680_07808 : List CellEndpoint := screenA100000Rows07680_07744++screenA100000Rows07744_07808
theorem screenA100000Block07680_07808 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07680 screenA100000Boundary07808 screenA100000Rows07680_07808 :=
  screenA100000Block07680_07744.append screenA100000Block07744_07808

def screenA100000Rows07808_07872 : List CellEndpoint := screenA100000Rows07808_07840++screenA100000Rows07840_07872
theorem screenA100000Block07808_07872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07808 screenA100000Boundary07872 screenA100000Rows07808_07872 :=
  screenA100000Block07808_07840.append screenA100000Block07840_07872

def screenA100000Rows07872_07936 : List CellEndpoint := screenA100000Rows07872_07904++screenA100000Rows07904_07936
theorem screenA100000Block07872_07936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07872 screenA100000Boundary07936 screenA100000Rows07872_07936 :=
  screenA100000Block07872_07904.append screenA100000Block07904_07936

def screenA100000Rows07808_07936 : List CellEndpoint := screenA100000Rows07808_07872++screenA100000Rows07872_07936
theorem screenA100000Block07808_07936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07808 screenA100000Boundary07936 screenA100000Rows07808_07936 :=
  screenA100000Block07808_07872.append screenA100000Block07872_07936

def screenA100000Rows07680_07936 : List CellEndpoint := screenA100000Rows07680_07808++screenA100000Rows07808_07936
theorem screenA100000Block07680_07936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07680 screenA100000Boundary07936 screenA100000Rows07680_07936 :=
  screenA100000Block07680_07808.append screenA100000Block07808_07936

end V8.RealModel.ScreenGrid
