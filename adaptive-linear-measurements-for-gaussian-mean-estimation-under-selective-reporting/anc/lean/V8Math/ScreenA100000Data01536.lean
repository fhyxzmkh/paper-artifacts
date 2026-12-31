import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data01536

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows01536_01568 : List CellEndpoint := screenExample100000Rows01536_01568

theorem screenA100000Block01536_01568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01536 screenA100000Boundary01568 screenA100000Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01536_01568.quantiles
  · exact screenExample100000Block01536_01568.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01568_01600 : List CellEndpoint := screenExample100000Rows01568_01600

theorem screenA100000Block01568_01600 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01568 screenA100000Boundary01600 screenA100000Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01568_01600.quantiles
  · exact screenExample100000Block01568_01600.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01600_01632 : List CellEndpoint := screenExample100000Rows01600_01632

theorem screenA100000Block01600_01632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01600 screenA100000Boundary01632 screenA100000Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01600_01632.quantiles
  · exact screenExample100000Block01600_01632.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01632_01664 : List CellEndpoint := screenExample100000Rows01632_01664

theorem screenA100000Block01632_01664 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01632 screenA100000Boundary01664 screenA100000Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01632_01664.quantiles
  · exact screenExample100000Block01632_01664.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01664_01696 : List CellEndpoint := screenExample100000Rows01664_01696

theorem screenA100000Block01664_01696 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01664 screenA100000Boundary01696 screenA100000Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01664_01696.quantiles
  · exact screenExample100000Block01664_01696.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01696_01728 : List CellEndpoint := screenExample100000Rows01696_01728

theorem screenA100000Block01696_01728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01696 screenA100000Boundary01728 screenA100000Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01696_01728.quantiles
  · exact screenExample100000Block01696_01728.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01728_01760 : List CellEndpoint := screenExample100000Rows01728_01760

theorem screenA100000Block01728_01760 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01728 screenA100000Boundary01760 screenA100000Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01728_01760.quantiles
  · exact screenExample100000Block01728_01760.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01760_01792 : List CellEndpoint := screenExample100000Rows01760_01792

theorem screenA100000Block01760_01792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01760 screenA100000Boundary01792 screenA100000Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01760_01792.quantiles
  · exact screenExample100000Block01760_01792.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01536_01600 : List CellEndpoint := screenA100000Rows01536_01568++screenA100000Rows01568_01600
theorem screenA100000Block01536_01600 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01536 screenA100000Boundary01600 screenA100000Rows01536_01600 :=
  screenA100000Block01536_01568.append screenA100000Block01568_01600

def screenA100000Rows01600_01664 : List CellEndpoint := screenA100000Rows01600_01632++screenA100000Rows01632_01664
theorem screenA100000Block01600_01664 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01600 screenA100000Boundary01664 screenA100000Rows01600_01664 :=
  screenA100000Block01600_01632.append screenA100000Block01632_01664

def screenA100000Rows01536_01664 : List CellEndpoint := screenA100000Rows01536_01600++screenA100000Rows01600_01664
theorem screenA100000Block01536_01664 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01536 screenA100000Boundary01664 screenA100000Rows01536_01664 :=
  screenA100000Block01536_01600.append screenA100000Block01600_01664

def screenA100000Rows01664_01728 : List CellEndpoint := screenA100000Rows01664_01696++screenA100000Rows01696_01728
theorem screenA100000Block01664_01728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01664 screenA100000Boundary01728 screenA100000Rows01664_01728 :=
  screenA100000Block01664_01696.append screenA100000Block01696_01728

def screenA100000Rows01728_01792 : List CellEndpoint := screenA100000Rows01728_01760++screenA100000Rows01760_01792
theorem screenA100000Block01728_01792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01728 screenA100000Boundary01792 screenA100000Rows01728_01792 :=
  screenA100000Block01728_01760.append screenA100000Block01760_01792

def screenA100000Rows01664_01792 : List CellEndpoint := screenA100000Rows01664_01728++screenA100000Rows01728_01792
theorem screenA100000Block01664_01792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01664 screenA100000Boundary01792 screenA100000Rows01664_01792 :=
  screenA100000Block01664_01728.append screenA100000Block01728_01792

def screenA100000Rows01536_01792 : List CellEndpoint := screenA100000Rows01536_01664++screenA100000Rows01664_01792
theorem screenA100000Block01536_01792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01536 screenA100000Boundary01792 screenA100000Rows01536_01792 :=
  screenA100000Block01536_01664.append screenA100000Block01664_01792

end V8.RealModel.ScreenGrid
