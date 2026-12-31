import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data01280

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows01280_01312 : List CellEndpoint := screenExample100000Rows01280_01312

theorem screenA100000Block01280_01312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01280 screenA100000Boundary01312 screenA100000Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01280_01312.quantiles
  · exact screenExample100000Block01280_01312.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01312_01344 : List CellEndpoint := screenExample100000Rows01312_01344

theorem screenA100000Block01312_01344 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01312 screenA100000Boundary01344 screenA100000Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01312_01344.quantiles
  · exact screenExample100000Block01312_01344.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01344_01376 : List CellEndpoint := screenExample100000Rows01344_01376

theorem screenA100000Block01344_01376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01344 screenA100000Boundary01376 screenA100000Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01344_01376.quantiles
  · exact screenExample100000Block01344_01376.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01376_01408 : List CellEndpoint := screenExample100000Rows01376_01408

theorem screenA100000Block01376_01408 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01376 screenA100000Boundary01408 screenA100000Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01376_01408.quantiles
  · exact screenExample100000Block01376_01408.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01408_01440 : List CellEndpoint := screenExample100000Rows01408_01440

theorem screenA100000Block01408_01440 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01408 screenA100000Boundary01440 screenA100000Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01408_01440.quantiles
  · exact screenExample100000Block01408_01440.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01440_01472 : List CellEndpoint := screenExample100000Rows01440_01472

theorem screenA100000Block01440_01472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01440 screenA100000Boundary01472 screenA100000Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01440_01472.quantiles
  · exact screenExample100000Block01440_01472.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01472_01504 : List CellEndpoint := screenExample100000Rows01472_01504

theorem screenA100000Block01472_01504 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01472 screenA100000Boundary01504 screenA100000Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01472_01504.quantiles
  · exact screenExample100000Block01472_01504.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01504_01536 : List CellEndpoint := screenExample100000Rows01504_01536

theorem screenA100000Block01504_01536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01504 screenA100000Boundary01536 screenA100000Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01504_01536.quantiles
  · exact screenExample100000Block01504_01536.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01280_01344 : List CellEndpoint := screenA100000Rows01280_01312++screenA100000Rows01312_01344
theorem screenA100000Block01280_01344 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01280 screenA100000Boundary01344 screenA100000Rows01280_01344 :=
  screenA100000Block01280_01312.append screenA100000Block01312_01344

def screenA100000Rows01344_01408 : List CellEndpoint := screenA100000Rows01344_01376++screenA100000Rows01376_01408
theorem screenA100000Block01344_01408 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01344 screenA100000Boundary01408 screenA100000Rows01344_01408 :=
  screenA100000Block01344_01376.append screenA100000Block01376_01408

def screenA100000Rows01280_01408 : List CellEndpoint := screenA100000Rows01280_01344++screenA100000Rows01344_01408
theorem screenA100000Block01280_01408 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01280 screenA100000Boundary01408 screenA100000Rows01280_01408 :=
  screenA100000Block01280_01344.append screenA100000Block01344_01408

def screenA100000Rows01408_01472 : List CellEndpoint := screenA100000Rows01408_01440++screenA100000Rows01440_01472
theorem screenA100000Block01408_01472 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01408 screenA100000Boundary01472 screenA100000Rows01408_01472 :=
  screenA100000Block01408_01440.append screenA100000Block01440_01472

def screenA100000Rows01472_01536 : List CellEndpoint := screenA100000Rows01472_01504++screenA100000Rows01504_01536
theorem screenA100000Block01472_01536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01472 screenA100000Boundary01536 screenA100000Rows01472_01536 :=
  screenA100000Block01472_01504.append screenA100000Block01504_01536

def screenA100000Rows01408_01536 : List CellEndpoint := screenA100000Rows01408_01472++screenA100000Rows01472_01536
theorem screenA100000Block01408_01536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01408 screenA100000Boundary01536 screenA100000Rows01408_01536 :=
  screenA100000Block01408_01472.append screenA100000Block01472_01536

def screenA100000Rows01280_01536 : List CellEndpoint := screenA100000Rows01280_01408++screenA100000Rows01408_01536
theorem screenA100000Block01280_01536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01280 screenA100000Boundary01536 screenA100000Rows01280_01536 :=
  screenA100000Block01280_01408.append screenA100000Block01408_01536

end V8.RealModel.ScreenGrid
