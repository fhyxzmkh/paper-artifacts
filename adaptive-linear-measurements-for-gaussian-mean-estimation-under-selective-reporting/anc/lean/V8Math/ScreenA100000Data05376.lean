import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data05376

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows05376_05408 : List CellEndpoint := screenExample100000Rows05376_05408

theorem screenA100000Block05376_05408 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05376 screenA100000Boundary05408 screenA100000Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05376_05408.quantiles
  · exact screenExample100000Block05376_05408.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05408_05440 : List CellEndpoint := screenExample100000Rows05408_05440

theorem screenA100000Block05408_05440 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05408 screenA100000Boundary05440 screenA100000Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05408_05440.quantiles
  · exact screenExample100000Block05408_05440.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05440_05472 : List CellEndpoint := screenExample100000Rows05440_05472

theorem screenA100000Block05440_05472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05440 screenA100000Boundary05472 screenA100000Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05440_05472.quantiles
  · exact screenExample100000Block05440_05472.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05472_05504 : List CellEndpoint := screenExample100000Rows05472_05504

theorem screenA100000Block05472_05504 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05472 screenA100000Boundary05504 screenA100000Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05472_05504.quantiles
  · exact screenExample100000Block05472_05504.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05504_05536 : List CellEndpoint := screenExample100000Rows05504_05536

theorem screenA100000Block05504_05536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05504 screenA100000Boundary05536 screenA100000Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05504_05536.quantiles
  · exact screenExample100000Block05504_05536.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05536_05568 : List CellEndpoint := screenExample100000Rows05536_05568

theorem screenA100000Block05536_05568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05536 screenA100000Boundary05568 screenA100000Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05536_05568.quantiles
  · exact screenExample100000Block05536_05568.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05568_05600 : List CellEndpoint := screenExample100000Rows05568_05600

theorem screenA100000Block05568_05600 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05568 screenA100000Boundary05600 screenA100000Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05568_05600.quantiles
  · exact screenExample100000Block05568_05600.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05600_05632 : List CellEndpoint := screenExample100000Rows05600_05632

theorem screenA100000Block05600_05632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05600 screenA100000Boundary05632 screenA100000Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05600_05632.quantiles
  · exact screenExample100000Block05600_05632.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05376_05440 : List CellEndpoint := screenA100000Rows05376_05408++screenA100000Rows05408_05440
theorem screenA100000Block05376_05440 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05376 screenA100000Boundary05440 screenA100000Rows05376_05440 :=
  screenA100000Block05376_05408.append screenA100000Block05408_05440

def screenA100000Rows05440_05504 : List CellEndpoint := screenA100000Rows05440_05472++screenA100000Rows05472_05504
theorem screenA100000Block05440_05504 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05440 screenA100000Boundary05504 screenA100000Rows05440_05504 :=
  screenA100000Block05440_05472.append screenA100000Block05472_05504

def screenA100000Rows05376_05504 : List CellEndpoint := screenA100000Rows05376_05440++screenA100000Rows05440_05504
theorem screenA100000Block05376_05504 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05376 screenA100000Boundary05504 screenA100000Rows05376_05504 :=
  screenA100000Block05376_05440.append screenA100000Block05440_05504

def screenA100000Rows05504_05568 : List CellEndpoint := screenA100000Rows05504_05536++screenA100000Rows05536_05568
theorem screenA100000Block05504_05568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05504 screenA100000Boundary05568 screenA100000Rows05504_05568 :=
  screenA100000Block05504_05536.append screenA100000Block05536_05568

def screenA100000Rows05568_05632 : List CellEndpoint := screenA100000Rows05568_05600++screenA100000Rows05600_05632
theorem screenA100000Block05568_05632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05568 screenA100000Boundary05632 screenA100000Rows05568_05632 :=
  screenA100000Block05568_05600.append screenA100000Block05600_05632

def screenA100000Rows05504_05632 : List CellEndpoint := screenA100000Rows05504_05568++screenA100000Rows05568_05632
theorem screenA100000Block05504_05632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05504 screenA100000Boundary05632 screenA100000Rows05504_05632 :=
  screenA100000Block05504_05568.append screenA100000Block05568_05632

def screenA100000Rows05376_05632 : List CellEndpoint := screenA100000Rows05376_05504++screenA100000Rows05504_05632
theorem screenA100000Block05376_05632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05376 screenA100000Boundary05632 screenA100000Rows05376_05632 :=
  screenA100000Block05376_05504.append screenA100000Block05504_05632

end V8.RealModel.ScreenGrid
