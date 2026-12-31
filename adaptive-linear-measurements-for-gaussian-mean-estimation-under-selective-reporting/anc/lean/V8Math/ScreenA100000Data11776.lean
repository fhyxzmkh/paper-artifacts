import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data11776

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows11776_11808 : List CellEndpoint := screenExample100000Rows11776_11808

theorem screenA100000Block11776_11808 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11776 screenA100000Boundary11808 screenA100000Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11776_11808.quantiles
  · exact screenExample100000Block11776_11808.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11808_11840 : List CellEndpoint := screenExample100000Rows11808_11840

theorem screenA100000Block11808_11840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11808 screenA100000Boundary11840 screenA100000Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11808_11840.quantiles
  · exact screenExample100000Block11808_11840.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11840_11872 : List CellEndpoint := screenExample100000Rows11840_11872

theorem screenA100000Block11840_11872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11840 screenA100000Boundary11872 screenA100000Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11840_11872.quantiles
  · exact screenExample100000Block11840_11872.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11872_11904 : List CellEndpoint := screenExample100000Rows11872_11904

theorem screenA100000Block11872_11904 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11872 screenA100000Boundary11904 screenA100000Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11872_11904.quantiles
  · exact screenExample100000Block11872_11904.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11904_11936 : List CellEndpoint := screenExample100000Rows11904_11936

theorem screenA100000Block11904_11936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11904 screenA100000Boundary11936 screenA100000Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11904_11936.quantiles
  · exact screenExample100000Block11904_11936.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11936_11968 : List CellEndpoint := screenExample100000Rows11936_11968

theorem screenA100000Block11936_11968 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11936 screenA100000Boundary11968 screenA100000Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11936_11968.quantiles
  · exact screenExample100000Block11936_11968.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11968_12000 : List CellEndpoint := screenExample100000Rows11968_12000

theorem screenA100000Block11968_12000 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11968 screenA100000Boundary12000 screenA100000Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block11968_12000.quantiles
  · exact screenExample100000Block11968_12000.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12000_12032 : List CellEndpoint := screenExample100000Rows12000_12032

theorem screenA100000Block12000_12032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12000 screenA100000Boundary12032 screenA100000Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12000_12032.quantiles
  · exact screenExample100000Block12000_12032.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows11776_11840 : List CellEndpoint := screenA100000Rows11776_11808++screenA100000Rows11808_11840
theorem screenA100000Block11776_11840 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11776 screenA100000Boundary11840 screenA100000Rows11776_11840 :=
  screenA100000Block11776_11808.append screenA100000Block11808_11840

def screenA100000Rows11840_11904 : List CellEndpoint := screenA100000Rows11840_11872++screenA100000Rows11872_11904
theorem screenA100000Block11840_11904 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11840 screenA100000Boundary11904 screenA100000Rows11840_11904 :=
  screenA100000Block11840_11872.append screenA100000Block11872_11904

def screenA100000Rows11776_11904 : List CellEndpoint := screenA100000Rows11776_11840++screenA100000Rows11840_11904
theorem screenA100000Block11776_11904 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11776 screenA100000Boundary11904 screenA100000Rows11776_11904 :=
  screenA100000Block11776_11840.append screenA100000Block11840_11904

def screenA100000Rows11904_11968 : List CellEndpoint := screenA100000Rows11904_11936++screenA100000Rows11936_11968
theorem screenA100000Block11904_11968 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11904 screenA100000Boundary11968 screenA100000Rows11904_11968 :=
  screenA100000Block11904_11936.append screenA100000Block11936_11968

def screenA100000Rows11968_12032 : List CellEndpoint := screenA100000Rows11968_12000++screenA100000Rows12000_12032
theorem screenA100000Block11968_12032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11968 screenA100000Boundary12032 screenA100000Rows11968_12032 :=
  screenA100000Block11968_12000.append screenA100000Block12000_12032

def screenA100000Rows11904_12032 : List CellEndpoint := screenA100000Rows11904_11968++screenA100000Rows11968_12032
theorem screenA100000Block11904_12032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11904 screenA100000Boundary12032 screenA100000Rows11904_12032 :=
  screenA100000Block11904_11968.append screenA100000Block11968_12032

def screenA100000Rows11776_12032 : List CellEndpoint := screenA100000Rows11776_11904++screenA100000Rows11904_12032
theorem screenA100000Block11776_12032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11776 screenA100000Boundary12032 screenA100000Rows11776_12032 :=
  screenA100000Block11776_11904.append screenA100000Block11904_12032

end V8.RealModel.ScreenGrid
