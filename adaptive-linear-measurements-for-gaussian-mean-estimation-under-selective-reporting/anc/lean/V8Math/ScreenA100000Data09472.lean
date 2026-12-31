import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data09472

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows09472_09504 : List CellEndpoint := screenExample100000Rows09472_09504

theorem screenA100000Block09472_09504 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09472 screenA100000Boundary09504 screenA100000Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09472_09504.quantiles
  · exact screenExample100000Block09472_09504.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09504_09536 : List CellEndpoint := screenExample100000Rows09504_09536

theorem screenA100000Block09504_09536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09504 screenA100000Boundary09536 screenA100000Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09504_09536.quantiles
  · exact screenExample100000Block09504_09536.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09536_09568 : List CellEndpoint := screenExample100000Rows09536_09568

theorem screenA100000Block09536_09568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09536 screenA100000Boundary09568 screenA100000Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09536_09568.quantiles
  · exact screenExample100000Block09536_09568.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09568_09600 : List CellEndpoint := screenExample100000Rows09568_09600

theorem screenA100000Block09568_09600 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09568 screenA100000Boundary09600 screenA100000Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09568_09600.quantiles
  · exact screenExample100000Block09568_09600.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09600_09632 : List CellEndpoint := screenExample100000Rows09600_09632

theorem screenA100000Block09600_09632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09600 screenA100000Boundary09632 screenA100000Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09600_09632.quantiles
  · exact screenExample100000Block09600_09632.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09632_09664 : List CellEndpoint := screenExample100000Rows09632_09664

theorem screenA100000Block09632_09664 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09632 screenA100000Boundary09664 screenA100000Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09632_09664.quantiles
  · exact screenExample100000Block09632_09664.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09664_09696 : List CellEndpoint := screenExample100000Rows09664_09696

theorem screenA100000Block09664_09696 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09664 screenA100000Boundary09696 screenA100000Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09664_09696.quantiles
  · exact screenExample100000Block09664_09696.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09696_09728 : List CellEndpoint := screenExample100000Rows09696_09728

theorem screenA100000Block09696_09728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09696 screenA100000Boundary09728 screenA100000Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09696_09728.quantiles
  · exact screenExample100000Block09696_09728.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09472_09536 : List CellEndpoint := screenA100000Rows09472_09504++screenA100000Rows09504_09536
theorem screenA100000Block09472_09536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09472 screenA100000Boundary09536 screenA100000Rows09472_09536 :=
  screenA100000Block09472_09504.append screenA100000Block09504_09536

def screenA100000Rows09536_09600 : List CellEndpoint := screenA100000Rows09536_09568++screenA100000Rows09568_09600
theorem screenA100000Block09536_09600 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09536 screenA100000Boundary09600 screenA100000Rows09536_09600 :=
  screenA100000Block09536_09568.append screenA100000Block09568_09600

def screenA100000Rows09472_09600 : List CellEndpoint := screenA100000Rows09472_09536++screenA100000Rows09536_09600
theorem screenA100000Block09472_09600 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09472 screenA100000Boundary09600 screenA100000Rows09472_09600 :=
  screenA100000Block09472_09536.append screenA100000Block09536_09600

def screenA100000Rows09600_09664 : List CellEndpoint := screenA100000Rows09600_09632++screenA100000Rows09632_09664
theorem screenA100000Block09600_09664 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09600 screenA100000Boundary09664 screenA100000Rows09600_09664 :=
  screenA100000Block09600_09632.append screenA100000Block09632_09664

def screenA100000Rows09664_09728 : List CellEndpoint := screenA100000Rows09664_09696++screenA100000Rows09696_09728
theorem screenA100000Block09664_09728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09664 screenA100000Boundary09728 screenA100000Rows09664_09728 :=
  screenA100000Block09664_09696.append screenA100000Block09696_09728

def screenA100000Rows09600_09728 : List CellEndpoint := screenA100000Rows09600_09664++screenA100000Rows09664_09728
theorem screenA100000Block09600_09728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09600 screenA100000Boundary09728 screenA100000Rows09600_09728 :=
  screenA100000Block09600_09664.append screenA100000Block09664_09728

def screenA100000Rows09472_09728 : List CellEndpoint := screenA100000Rows09472_09600++screenA100000Rows09600_09728
theorem screenA100000Block09472_09728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09472 screenA100000Boundary09728 screenA100000Rows09472_09728 :=
  screenA100000Block09472_09600.append screenA100000Block09600_09728

end V8.RealModel.ScreenGrid
