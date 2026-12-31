import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data06656

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows06656_06688 : List CellEndpoint := screenExample100000Rows06656_06688

theorem screenA100000Block06656_06688 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06656 screenA100000Boundary06688 screenA100000Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06656_06688.quantiles
  · exact screenExample100000Block06656_06688.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06688_06720 : List CellEndpoint := screenExample100000Rows06688_06720

theorem screenA100000Block06688_06720 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06688 screenA100000Boundary06720 screenA100000Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06688_06720.quantiles
  · exact screenExample100000Block06688_06720.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06720_06752 : List CellEndpoint := screenExample100000Rows06720_06752

theorem screenA100000Block06720_06752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06720 screenA100000Boundary06752 screenA100000Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06720_06752.quantiles
  · exact screenExample100000Block06720_06752.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06752_06784 : List CellEndpoint := screenExample100000Rows06752_06784

theorem screenA100000Block06752_06784 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06752 screenA100000Boundary06784 screenA100000Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06752_06784.quantiles
  · exact screenExample100000Block06752_06784.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06784_06816 : List CellEndpoint := screenExample100000Rows06784_06816

theorem screenA100000Block06784_06816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06784 screenA100000Boundary06816 screenA100000Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06784_06816.quantiles
  · exact screenExample100000Block06784_06816.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06816_06848 : List CellEndpoint := screenExample100000Rows06816_06848

theorem screenA100000Block06816_06848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06816 screenA100000Boundary06848 screenA100000Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06816_06848.quantiles
  · exact screenExample100000Block06816_06848.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06848_06880 : List CellEndpoint := screenExample100000Rows06848_06880

theorem screenA100000Block06848_06880 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06848 screenA100000Boundary06880 screenA100000Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06848_06880.quantiles
  · exact screenExample100000Block06848_06880.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06880_06912 : List CellEndpoint := screenExample100000Rows06880_06912

theorem screenA100000Block06880_06912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06880 screenA100000Boundary06912 screenA100000Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06880_06912.quantiles
  · exact screenExample100000Block06880_06912.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06656_06720 : List CellEndpoint := screenA100000Rows06656_06688++screenA100000Rows06688_06720
theorem screenA100000Block06656_06720 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06656 screenA100000Boundary06720 screenA100000Rows06656_06720 :=
  screenA100000Block06656_06688.append screenA100000Block06688_06720

def screenA100000Rows06720_06784 : List CellEndpoint := screenA100000Rows06720_06752++screenA100000Rows06752_06784
theorem screenA100000Block06720_06784 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06720 screenA100000Boundary06784 screenA100000Rows06720_06784 :=
  screenA100000Block06720_06752.append screenA100000Block06752_06784

def screenA100000Rows06656_06784 : List CellEndpoint := screenA100000Rows06656_06720++screenA100000Rows06720_06784
theorem screenA100000Block06656_06784 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06656 screenA100000Boundary06784 screenA100000Rows06656_06784 :=
  screenA100000Block06656_06720.append screenA100000Block06720_06784

def screenA100000Rows06784_06848 : List CellEndpoint := screenA100000Rows06784_06816++screenA100000Rows06816_06848
theorem screenA100000Block06784_06848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06784 screenA100000Boundary06848 screenA100000Rows06784_06848 :=
  screenA100000Block06784_06816.append screenA100000Block06816_06848

def screenA100000Rows06848_06912 : List CellEndpoint := screenA100000Rows06848_06880++screenA100000Rows06880_06912
theorem screenA100000Block06848_06912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06848 screenA100000Boundary06912 screenA100000Rows06848_06912 :=
  screenA100000Block06848_06880.append screenA100000Block06880_06912

def screenA100000Rows06784_06912 : List CellEndpoint := screenA100000Rows06784_06848++screenA100000Rows06848_06912
theorem screenA100000Block06784_06912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06784 screenA100000Boundary06912 screenA100000Rows06784_06912 :=
  screenA100000Block06784_06848.append screenA100000Block06848_06912

def screenA100000Rows06656_06912 : List CellEndpoint := screenA100000Rows06656_06784++screenA100000Rows06784_06912
theorem screenA100000Block06656_06912 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06656 screenA100000Boundary06912 screenA100000Rows06656_06912 :=
  screenA100000Block06656_06784.append screenA100000Block06784_06912

end V8.RealModel.ScreenGrid
