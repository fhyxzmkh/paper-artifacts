import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data13312

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows13312_13344 : List CellEndpoint := screenExample100000Rows13312_13344

theorem screenA100000Block13312_13344 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13312 screenA100000Boundary13344 screenA100000Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13312_13344.quantiles
  · exact screenExample100000Block13312_13344.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13344_13376 : List CellEndpoint := screenExample100000Rows13344_13376

theorem screenA100000Block13344_13376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13344 screenA100000Boundary13376 screenA100000Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13344_13376.quantiles
  · exact screenExample100000Block13344_13376.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13376_13408 : List CellEndpoint := screenExample100000Rows13376_13408

theorem screenA100000Block13376_13408 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13376 screenA100000Boundary13408 screenA100000Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13376_13408.quantiles
  · exact screenExample100000Block13376_13408.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13408_13440 : List CellEndpoint := screenExample100000Rows13408_13440

theorem screenA100000Block13408_13440 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13408 screenA100000Boundary13440 screenA100000Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13408_13440.quantiles
  · exact screenExample100000Block13408_13440.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13440_13472 : List CellEndpoint := screenExample100000Rows13440_13472

theorem screenA100000Block13440_13472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13440 screenA100000Boundary13472 screenA100000Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13440_13472.quantiles
  · exact screenExample100000Block13440_13472.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13472_13504 : List CellEndpoint := screenExample100000Rows13472_13504

theorem screenA100000Block13472_13504 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13472 screenA100000Boundary13504 screenA100000Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13472_13504.quantiles
  · exact screenExample100000Block13472_13504.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13504_13536 : List CellEndpoint := screenExample100000Rows13504_13536

theorem screenA100000Block13504_13536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13504 screenA100000Boundary13536 screenA100000Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13504_13536.quantiles
  · exact screenExample100000Block13504_13536.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13536_13568 : List CellEndpoint := screenExample100000Rows13536_13568

theorem screenA100000Block13536_13568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13536 screenA100000Boundary13568 screenA100000Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block13536_13568.quantiles
  · exact screenExample100000Block13536_13568.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows13312_13376 : List CellEndpoint := screenA100000Rows13312_13344++screenA100000Rows13344_13376
theorem screenA100000Block13312_13376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13312 screenA100000Boundary13376 screenA100000Rows13312_13376 :=
  screenA100000Block13312_13344.append screenA100000Block13344_13376

def screenA100000Rows13376_13440 : List CellEndpoint := screenA100000Rows13376_13408++screenA100000Rows13408_13440
theorem screenA100000Block13376_13440 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13376 screenA100000Boundary13440 screenA100000Rows13376_13440 :=
  screenA100000Block13376_13408.append screenA100000Block13408_13440

def screenA100000Rows13312_13440 : List CellEndpoint := screenA100000Rows13312_13376++screenA100000Rows13376_13440
theorem screenA100000Block13312_13440 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13312 screenA100000Boundary13440 screenA100000Rows13312_13440 :=
  screenA100000Block13312_13376.append screenA100000Block13376_13440

def screenA100000Rows13440_13504 : List CellEndpoint := screenA100000Rows13440_13472++screenA100000Rows13472_13504
theorem screenA100000Block13440_13504 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13440 screenA100000Boundary13504 screenA100000Rows13440_13504 :=
  screenA100000Block13440_13472.append screenA100000Block13472_13504

def screenA100000Rows13504_13568 : List CellEndpoint := screenA100000Rows13504_13536++screenA100000Rows13536_13568
theorem screenA100000Block13504_13568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13504 screenA100000Boundary13568 screenA100000Rows13504_13568 :=
  screenA100000Block13504_13536.append screenA100000Block13536_13568

def screenA100000Rows13440_13568 : List CellEndpoint := screenA100000Rows13440_13504++screenA100000Rows13504_13568
theorem screenA100000Block13440_13568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13440 screenA100000Boundary13568 screenA100000Rows13440_13568 :=
  screenA100000Block13440_13504.append screenA100000Block13504_13568

def screenA100000Rows13312_13568 : List CellEndpoint := screenA100000Rows13312_13440++screenA100000Rows13440_13568
theorem screenA100000Block13312_13568 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13312 screenA100000Boundary13568 screenA100000Rows13312_13568 :=
  screenA100000Block13312_13440.append screenA100000Block13440_13568

end V8.RealModel.ScreenGrid
