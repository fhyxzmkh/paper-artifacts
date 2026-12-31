import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data10752

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows10752_10784 : List CellEndpoint := screenExample100000Rows10752_10784

theorem screenA100000Block10752_10784 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10752 screenA100000Boundary10784 screenA100000Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10752_10784.quantiles
  · exact screenExample100000Block10752_10784.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10784_10816 : List CellEndpoint := screenExample100000Rows10784_10816

theorem screenA100000Block10784_10816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10784 screenA100000Boundary10816 screenA100000Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10784_10816.quantiles
  · exact screenExample100000Block10784_10816.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10816_10848 : List CellEndpoint := screenExample100000Rows10816_10848

theorem screenA100000Block10816_10848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10816 screenA100000Boundary10848 screenA100000Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10816_10848.quantiles
  · exact screenExample100000Block10816_10848.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10848_10880 : List CellEndpoint := screenExample100000Rows10848_10880

theorem screenA100000Block10848_10880 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10848 screenA100000Boundary10880 screenA100000Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10848_10880.quantiles
  · exact screenExample100000Block10848_10880.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10880_10912 : List CellEndpoint := screenExample100000Rows10880_10912

theorem screenA100000Block10880_10912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10880 screenA100000Boundary10912 screenA100000Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10880_10912.quantiles
  · exact screenExample100000Block10880_10912.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10912_10944 : List CellEndpoint := screenExample100000Rows10912_10944

theorem screenA100000Block10912_10944 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10912 screenA100000Boundary10944 screenA100000Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10912_10944.quantiles
  · exact screenExample100000Block10912_10944.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10944_10976 : List CellEndpoint := screenExample100000Rows10944_10976

theorem screenA100000Block10944_10976 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10944 screenA100000Boundary10976 screenA100000Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10944_10976.quantiles
  · exact screenExample100000Block10944_10976.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10976_11008 : List CellEndpoint := screenExample100000Rows10976_11008

theorem screenA100000Block10976_11008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10976 screenA100000Boundary11008 screenA100000Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10976_11008.quantiles
  · exact screenExample100000Block10976_11008.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10752_10816 : List CellEndpoint := screenA100000Rows10752_10784++screenA100000Rows10784_10816
theorem screenA100000Block10752_10816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10752 screenA100000Boundary10816 screenA100000Rows10752_10816 :=
  screenA100000Block10752_10784.append screenA100000Block10784_10816

def screenA100000Rows10816_10880 : List CellEndpoint := screenA100000Rows10816_10848++screenA100000Rows10848_10880
theorem screenA100000Block10816_10880 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10816 screenA100000Boundary10880 screenA100000Rows10816_10880 :=
  screenA100000Block10816_10848.append screenA100000Block10848_10880

def screenA100000Rows10752_10880 : List CellEndpoint := screenA100000Rows10752_10816++screenA100000Rows10816_10880
theorem screenA100000Block10752_10880 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10752 screenA100000Boundary10880 screenA100000Rows10752_10880 :=
  screenA100000Block10752_10816.append screenA100000Block10816_10880

def screenA100000Rows10880_10944 : List CellEndpoint := screenA100000Rows10880_10912++screenA100000Rows10912_10944
theorem screenA100000Block10880_10944 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10880 screenA100000Boundary10944 screenA100000Rows10880_10944 :=
  screenA100000Block10880_10912.append screenA100000Block10912_10944

def screenA100000Rows10944_11008 : List CellEndpoint := screenA100000Rows10944_10976++screenA100000Rows10976_11008
theorem screenA100000Block10944_11008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10944 screenA100000Boundary11008 screenA100000Rows10944_11008 :=
  screenA100000Block10944_10976.append screenA100000Block10976_11008

def screenA100000Rows10880_11008 : List CellEndpoint := screenA100000Rows10880_10944++screenA100000Rows10944_11008
theorem screenA100000Block10880_11008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10880 screenA100000Boundary11008 screenA100000Rows10880_11008 :=
  screenA100000Block10880_10944.append screenA100000Block10944_11008

def screenA100000Rows10752_11008 : List CellEndpoint := screenA100000Rows10752_10880++screenA100000Rows10880_11008
theorem screenA100000Block10752_11008 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10752 screenA100000Boundary11008 screenA100000Rows10752_11008 :=
  screenA100000Block10752_10880.append screenA100000Block10880_11008

end V8.RealModel.ScreenGrid
