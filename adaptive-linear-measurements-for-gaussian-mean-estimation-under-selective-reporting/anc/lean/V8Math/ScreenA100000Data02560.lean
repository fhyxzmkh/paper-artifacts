import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data02560

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows02560_02592 : List CellEndpoint := screenExample100000Rows02560_02592

theorem screenA100000Block02560_02592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02560 screenA100000Boundary02592 screenA100000Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02560_02592.quantiles
  · exact screenExample100000Block02560_02592.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02592_02624 : List CellEndpoint := screenExample100000Rows02592_02624

theorem screenA100000Block02592_02624 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02592 screenA100000Boundary02624 screenA100000Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02592_02624.quantiles
  · exact screenExample100000Block02592_02624.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02624_02656 : List CellEndpoint := screenExample100000Rows02624_02656

theorem screenA100000Block02624_02656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02624 screenA100000Boundary02656 screenA100000Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02624_02656.quantiles
  · exact screenExample100000Block02624_02656.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02656_02688 : List CellEndpoint := screenExample100000Rows02656_02688

theorem screenA100000Block02656_02688 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02656 screenA100000Boundary02688 screenA100000Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02656_02688.quantiles
  · exact screenExample100000Block02656_02688.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02688_02720 : List CellEndpoint := screenExample100000Rows02688_02720

theorem screenA100000Block02688_02720 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02688 screenA100000Boundary02720 screenA100000Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02688_02720.quantiles
  · exact screenExample100000Block02688_02720.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02720_02752 : List CellEndpoint := screenExample100000Rows02720_02752

theorem screenA100000Block02720_02752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02720 screenA100000Boundary02752 screenA100000Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02720_02752.quantiles
  · exact screenExample100000Block02720_02752.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02752_02784 : List CellEndpoint := screenExample100000Rows02752_02784

theorem screenA100000Block02752_02784 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02752 screenA100000Boundary02784 screenA100000Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02752_02784.quantiles
  · exact screenExample100000Block02752_02784.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02784_02816 : List CellEndpoint := screenExample100000Rows02784_02816

theorem screenA100000Block02784_02816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02784 screenA100000Boundary02816 screenA100000Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02784_02816.quantiles
  · exact screenExample100000Block02784_02816.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02560_02624 : List CellEndpoint := screenA100000Rows02560_02592++screenA100000Rows02592_02624
theorem screenA100000Block02560_02624 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02560 screenA100000Boundary02624 screenA100000Rows02560_02624 :=
  screenA100000Block02560_02592.append screenA100000Block02592_02624

def screenA100000Rows02624_02688 : List CellEndpoint := screenA100000Rows02624_02656++screenA100000Rows02656_02688
theorem screenA100000Block02624_02688 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02624 screenA100000Boundary02688 screenA100000Rows02624_02688 :=
  screenA100000Block02624_02656.append screenA100000Block02656_02688

def screenA100000Rows02560_02688 : List CellEndpoint := screenA100000Rows02560_02624++screenA100000Rows02624_02688
theorem screenA100000Block02560_02688 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02560 screenA100000Boundary02688 screenA100000Rows02560_02688 :=
  screenA100000Block02560_02624.append screenA100000Block02624_02688

def screenA100000Rows02688_02752 : List CellEndpoint := screenA100000Rows02688_02720++screenA100000Rows02720_02752
theorem screenA100000Block02688_02752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02688 screenA100000Boundary02752 screenA100000Rows02688_02752 :=
  screenA100000Block02688_02720.append screenA100000Block02720_02752

def screenA100000Rows02752_02816 : List CellEndpoint := screenA100000Rows02752_02784++screenA100000Rows02784_02816
theorem screenA100000Block02752_02816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02752 screenA100000Boundary02816 screenA100000Rows02752_02816 :=
  screenA100000Block02752_02784.append screenA100000Block02784_02816

def screenA100000Rows02688_02816 : List CellEndpoint := screenA100000Rows02688_02752++screenA100000Rows02752_02816
theorem screenA100000Block02688_02816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02688 screenA100000Boundary02816 screenA100000Rows02688_02816 :=
  screenA100000Block02688_02752.append screenA100000Block02752_02816

def screenA100000Rows02560_02816 : List CellEndpoint := screenA100000Rows02560_02688++screenA100000Rows02688_02816
theorem screenA100000Block02560_02816 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02560 screenA100000Boundary02816 screenA100000Rows02560_02816 :=
  screenA100000Block02560_02688.append screenA100000Block02688_02816

end V8.RealModel.ScreenGrid
