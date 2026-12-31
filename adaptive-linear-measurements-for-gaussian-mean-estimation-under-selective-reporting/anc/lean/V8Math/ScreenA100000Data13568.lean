import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data13568

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows13568_13600 : List CellEndpoint := screenExample100000Rows13568_13600

theorem screenA100000Block13568_13600 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13568 screenA100000Boundary13600 screenA100000Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13568_13600.quantiles
  · exact screenExample100000Block13568_13600.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13600_13632 : List CellEndpoint := screenExample100000Rows13600_13632

theorem screenA100000Block13600_13632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13600 screenA100000Boundary13632 screenA100000Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13600_13632.quantiles
  · exact screenExample100000Block13600_13632.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13632_13664 : List CellEndpoint := screenExample100000Rows13632_13664

theorem screenA100000Block13632_13664 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13632 screenA100000Boundary13664 screenA100000Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13632_13664.quantiles
  · exact screenExample100000Block13632_13664.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13664_13696 : List CellEndpoint := screenExample100000Rows13664_13696

theorem screenA100000Block13664_13696 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13664 screenA100000Boundary13696 screenA100000Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13664_13696.quantiles
  · exact screenExample100000Block13664_13696.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13696_13728 : List CellEndpoint := screenExample100000Rows13696_13728

theorem screenA100000Block13696_13728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13696 screenA100000Boundary13728 screenA100000Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13696_13728.quantiles
  · exact screenExample100000Block13696_13728.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13728_13760 : List CellEndpoint := screenExample100000Rows13728_13760

theorem screenA100000Block13728_13760 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13728 screenA100000Boundary13760 screenA100000Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13728_13760.quantiles
  · exact screenExample100000Block13728_13760.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13760_13792 : List CellEndpoint := screenExample100000Rows13760_13792

theorem screenA100000Block13760_13792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13760 screenA100000Boundary13792 screenA100000Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13760_13792.quantiles
  · exact screenExample100000Block13760_13792.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13792_13824 : List CellEndpoint := screenExample100000Rows13792_13824

theorem screenA100000Block13792_13824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13792 screenA100000Boundary13824 screenA100000Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13792_13824.quantiles
  · exact screenExample100000Block13792_13824.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13568_13632 : List CellEndpoint := screenA100000Rows13568_13600++screenA100000Rows13600_13632
theorem screenA100000Block13568_13632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13568 screenA100000Boundary13632 screenA100000Rows13568_13632 :=
  screenA100000Block13568_13600.append screenA100000Block13600_13632

def screenA100000Rows13632_13696 : List CellEndpoint := screenA100000Rows13632_13664++screenA100000Rows13664_13696
theorem screenA100000Block13632_13696 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13632 screenA100000Boundary13696 screenA100000Rows13632_13696 :=
  screenA100000Block13632_13664.append screenA100000Block13664_13696

def screenA100000Rows13568_13696 : List CellEndpoint := screenA100000Rows13568_13632++screenA100000Rows13632_13696
theorem screenA100000Block13568_13696 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13568 screenA100000Boundary13696 screenA100000Rows13568_13696 :=
  screenA100000Block13568_13632.append screenA100000Block13632_13696

def screenA100000Rows13696_13760 : List CellEndpoint := screenA100000Rows13696_13728++screenA100000Rows13728_13760
theorem screenA100000Block13696_13760 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13696 screenA100000Boundary13760 screenA100000Rows13696_13760 :=
  screenA100000Block13696_13728.append screenA100000Block13728_13760

def screenA100000Rows13760_13824 : List CellEndpoint := screenA100000Rows13760_13792++screenA100000Rows13792_13824
theorem screenA100000Block13760_13824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13760 screenA100000Boundary13824 screenA100000Rows13760_13824 :=
  screenA100000Block13760_13792.append screenA100000Block13792_13824

def screenA100000Rows13696_13824 : List CellEndpoint := screenA100000Rows13696_13760++screenA100000Rows13760_13824
theorem screenA100000Block13696_13824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13696 screenA100000Boundary13824 screenA100000Rows13696_13824 :=
  screenA100000Block13696_13760.append screenA100000Block13760_13824

def screenA100000Rows13568_13824 : List CellEndpoint := screenA100000Rows13568_13696++screenA100000Rows13696_13824
theorem screenA100000Block13568_13824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13568 screenA100000Boundary13824 screenA100000Rows13568_13824 :=
  screenA100000Block13568_13696.append screenA100000Block13696_13824

end V8.RealModel.ScreenGrid
