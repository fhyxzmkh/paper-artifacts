import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data14592

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows14592_14624 : List CellEndpoint := screenExample100000Rows14592_14624

theorem screenA100000Block14592_14624 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14592 screenA100000Boundary14624 screenA100000Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14592_14624.quantiles
  · exact screenExample100000Block14592_14624.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14624_14656 : List CellEndpoint := screenExample100000Rows14624_14656

theorem screenA100000Block14624_14656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14624 screenA100000Boundary14656 screenA100000Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14624_14656.quantiles
  · exact screenExample100000Block14624_14656.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14656_14688 : List CellEndpoint := screenExample100000Rows14656_14688

theorem screenA100000Block14656_14688 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14656 screenA100000Boundary14688 screenA100000Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14656_14688.quantiles
  · exact screenExample100000Block14656_14688.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14688_14720 : List CellEndpoint := screenExample100000Rows14688_14720

theorem screenA100000Block14688_14720 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14688 screenA100000Boundary14720 screenA100000Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14688_14720.quantiles
  · exact screenExample100000Block14688_14720.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14720_14752 : List CellEndpoint := screenExample100000Rows14720_14752

theorem screenA100000Block14720_14752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14720 screenA100000Boundary14752 screenA100000Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14720_14752.quantiles
  · exact screenExample100000Block14720_14752.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14752_14784 : List CellEndpoint := screenExample100000Rows14752_14784

theorem screenA100000Block14752_14784 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14752 screenA100000Boundary14784 screenA100000Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14752_14784.quantiles
  · exact screenExample100000Block14752_14784.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14784_14816 : List CellEndpoint := screenExample100000Rows14784_14816

theorem screenA100000Block14784_14816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14784 screenA100000Boundary14816 screenA100000Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14784_14816.quantiles
  · exact screenExample100000Block14784_14816.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14816_14848 : List CellEndpoint := screenExample100000Rows14816_14848

theorem screenA100000Block14816_14848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14816 screenA100000Boundary14848 screenA100000Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14816_14848.quantiles
  · exact screenExample100000Block14816_14848.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14592_14656 : List CellEndpoint := screenA100000Rows14592_14624++screenA100000Rows14624_14656
theorem screenA100000Block14592_14656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14592 screenA100000Boundary14656 screenA100000Rows14592_14656 :=
  screenA100000Block14592_14624.append screenA100000Block14624_14656

def screenA100000Rows14656_14720 : List CellEndpoint := screenA100000Rows14656_14688++screenA100000Rows14688_14720
theorem screenA100000Block14656_14720 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14656 screenA100000Boundary14720 screenA100000Rows14656_14720 :=
  screenA100000Block14656_14688.append screenA100000Block14688_14720

def screenA100000Rows14592_14720 : List CellEndpoint := screenA100000Rows14592_14656++screenA100000Rows14656_14720
theorem screenA100000Block14592_14720 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14592 screenA100000Boundary14720 screenA100000Rows14592_14720 :=
  screenA100000Block14592_14656.append screenA100000Block14656_14720

def screenA100000Rows14720_14784 : List CellEndpoint := screenA100000Rows14720_14752++screenA100000Rows14752_14784
theorem screenA100000Block14720_14784 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14720 screenA100000Boundary14784 screenA100000Rows14720_14784 :=
  screenA100000Block14720_14752.append screenA100000Block14752_14784

def screenA100000Rows14784_14848 : List CellEndpoint := screenA100000Rows14784_14816++screenA100000Rows14816_14848
theorem screenA100000Block14784_14848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14784 screenA100000Boundary14848 screenA100000Rows14784_14848 :=
  screenA100000Block14784_14816.append screenA100000Block14816_14848

def screenA100000Rows14720_14848 : List CellEndpoint := screenA100000Rows14720_14784++screenA100000Rows14784_14848
theorem screenA100000Block14720_14848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14720 screenA100000Boundary14848 screenA100000Rows14720_14848 :=
  screenA100000Block14720_14784.append screenA100000Block14784_14848

def screenA100000Rows14592_14848 : List CellEndpoint := screenA100000Rows14592_14720++screenA100000Rows14720_14848
theorem screenA100000Block14592_14848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14592 screenA100000Boundary14848 screenA100000Rows14592_14848 :=
  screenA100000Block14592_14720.append screenA100000Block14720_14848

end V8.RealModel.ScreenGrid
