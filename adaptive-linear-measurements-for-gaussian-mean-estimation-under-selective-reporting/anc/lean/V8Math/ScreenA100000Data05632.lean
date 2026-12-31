import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data05632

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows05632_05664 : List CellEndpoint := screenExample100000Rows05632_05664

theorem screenA100000Block05632_05664 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05632 screenA100000Boundary05664 screenA100000Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05632_05664.quantiles
  · exact screenExample100000Block05632_05664.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05664_05696 : List CellEndpoint := screenExample100000Rows05664_05696

theorem screenA100000Block05664_05696 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05664 screenA100000Boundary05696 screenA100000Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05664_05696.quantiles
  · exact screenExample100000Block05664_05696.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05696_05728 : List CellEndpoint := screenExample100000Rows05696_05728

theorem screenA100000Block05696_05728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05696 screenA100000Boundary05728 screenA100000Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05696_05728.quantiles
  · exact screenExample100000Block05696_05728.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05728_05760 : List CellEndpoint := screenExample100000Rows05728_05760

theorem screenA100000Block05728_05760 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05728 screenA100000Boundary05760 screenA100000Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05728_05760.quantiles
  · exact screenExample100000Block05728_05760.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05760_05792 : List CellEndpoint := screenExample100000Rows05760_05792

theorem screenA100000Block05760_05792 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05760 screenA100000Boundary05792 screenA100000Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05760_05792.quantiles
  · exact screenExample100000Block05760_05792.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05792_05824 : List CellEndpoint := screenExample100000Rows05792_05824

theorem screenA100000Block05792_05824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05792 screenA100000Boundary05824 screenA100000Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05792_05824.quantiles
  · exact screenExample100000Block05792_05824.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05824_05856 : List CellEndpoint := screenExample100000Rows05824_05856

theorem screenA100000Block05824_05856 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05824 screenA100000Boundary05856 screenA100000Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05824_05856.quantiles
  · exact screenExample100000Block05824_05856.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05856_05888 : List CellEndpoint := screenExample100000Rows05856_05888

theorem screenA100000Block05856_05888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05856 screenA100000Boundary05888 screenA100000Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05856_05888.quantiles
  · exact screenExample100000Block05856_05888.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05632_05696 : List CellEndpoint := screenA100000Rows05632_05664++screenA100000Rows05664_05696
theorem screenA100000Block05632_05696 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05632 screenA100000Boundary05696 screenA100000Rows05632_05696 :=
  screenA100000Block05632_05664.append screenA100000Block05664_05696

def screenA100000Rows05696_05760 : List CellEndpoint := screenA100000Rows05696_05728++screenA100000Rows05728_05760
theorem screenA100000Block05696_05760 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05696 screenA100000Boundary05760 screenA100000Rows05696_05760 :=
  screenA100000Block05696_05728.append screenA100000Block05728_05760

def screenA100000Rows05632_05760 : List CellEndpoint := screenA100000Rows05632_05696++screenA100000Rows05696_05760
theorem screenA100000Block05632_05760 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05632 screenA100000Boundary05760 screenA100000Rows05632_05760 :=
  screenA100000Block05632_05696.append screenA100000Block05696_05760

def screenA100000Rows05760_05824 : List CellEndpoint := screenA100000Rows05760_05792++screenA100000Rows05792_05824
theorem screenA100000Block05760_05824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05760 screenA100000Boundary05824 screenA100000Rows05760_05824 :=
  screenA100000Block05760_05792.append screenA100000Block05792_05824

def screenA100000Rows05824_05888 : List CellEndpoint := screenA100000Rows05824_05856++screenA100000Rows05856_05888
theorem screenA100000Block05824_05888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05824 screenA100000Boundary05888 screenA100000Rows05824_05888 :=
  screenA100000Block05824_05856.append screenA100000Block05856_05888

def screenA100000Rows05760_05888 : List CellEndpoint := screenA100000Rows05760_05824++screenA100000Rows05824_05888
theorem screenA100000Block05760_05888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05760 screenA100000Boundary05888 screenA100000Rows05760_05888 :=
  screenA100000Block05760_05824.append screenA100000Block05824_05888

def screenA100000Rows05632_05888 : List CellEndpoint := screenA100000Rows05632_05760++screenA100000Rows05760_05888
theorem screenA100000Block05632_05888 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05632 screenA100000Boundary05888 screenA100000Rows05632_05888 :=
  screenA100000Block05632_05760.append screenA100000Block05760_05888

end V8.RealModel.ScreenGrid
