import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows15872_15904 : List CellEndpoint := screenExample100000Rows15872_15904

theorem screenA100000Block15872_15904 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15872 screenA100000Boundary15904 screenA100000Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15872_15904.quantiles
  · exact screenExample100000Block15872_15904.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15904_15936 : List CellEndpoint := screenExample100000Rows15904_15936

theorem screenA100000Block15904_15936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15904 screenA100000Boundary15936 screenA100000Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15904_15936.quantiles
  · exact screenExample100000Block15904_15936.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15936_15968 : List CellEndpoint := screenExample100000Rows15936_15968

theorem screenA100000Block15936_15968 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15936 screenA100000Boundary15968 screenA100000Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15936_15968.quantiles
  · exact screenExample100000Block15936_15968.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15968_16000 : List CellEndpoint := screenExample100000Rows15968_16000

theorem screenA100000Block15968_16000 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15968 screenA100000Boundary16000 screenA100000Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block15968_16000.quantiles
  · exact screenExample100000Block15968_16000.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16000_16032 : List CellEndpoint := screenExample100000Rows16000_16032

theorem screenA100000Block16000_16032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16000 screenA100000Boundary16032 screenA100000Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16000_16032.quantiles
  · exact screenExample100000Block16000_16032.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16032_16064 : List CellEndpoint := screenExample100000Rows16032_16064

theorem screenA100000Block16032_16064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16032 screenA100000Boundary16064 screenA100000Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16032_16064.quantiles
  · exact screenExample100000Block16032_16064.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16064_16096 : List CellEndpoint := screenExample100000Rows16064_16096

theorem screenA100000Block16064_16096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16064 screenA100000Boundary16096 screenA100000Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16064_16096.quantiles
  · exact screenExample100000Block16064_16096.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16096_16128 : List CellEndpoint := screenExample100000Rows16096_16128

theorem screenA100000Block16096_16128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16096 screenA100000Boundary16128 screenA100000Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16096_16128.quantiles
  · exact screenExample100000Block16096_16128.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows15872_15936 : List CellEndpoint := screenA100000Rows15872_15904++screenA100000Rows15904_15936
theorem screenA100000Block15872_15936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15872 screenA100000Boundary15936 screenA100000Rows15872_15936 :=
  screenA100000Block15872_15904.append screenA100000Block15904_15936

def screenA100000Rows15936_16000 : List CellEndpoint := screenA100000Rows15936_15968++screenA100000Rows15968_16000
theorem screenA100000Block15936_16000 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15936 screenA100000Boundary16000 screenA100000Rows15936_16000 :=
  screenA100000Block15936_15968.append screenA100000Block15968_16000

def screenA100000Rows15872_16000 : List CellEndpoint := screenA100000Rows15872_15936++screenA100000Rows15936_16000
theorem screenA100000Block15872_16000 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15872 screenA100000Boundary16000 screenA100000Rows15872_16000 :=
  screenA100000Block15872_15936.append screenA100000Block15936_16000

def screenA100000Rows16000_16064 : List CellEndpoint := screenA100000Rows16000_16032++screenA100000Rows16032_16064
theorem screenA100000Block16000_16064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16000 screenA100000Boundary16064 screenA100000Rows16000_16064 :=
  screenA100000Block16000_16032.append screenA100000Block16032_16064

def screenA100000Rows16064_16128 : List CellEndpoint := screenA100000Rows16064_16096++screenA100000Rows16096_16128
theorem screenA100000Block16064_16128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16064 screenA100000Boundary16128 screenA100000Rows16064_16128 :=
  screenA100000Block16064_16096.append screenA100000Block16096_16128

def screenA100000Rows16000_16128 : List CellEndpoint := screenA100000Rows16000_16064++screenA100000Rows16064_16128
theorem screenA100000Block16000_16128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16000 screenA100000Boundary16128 screenA100000Rows16000_16128 :=
  screenA100000Block16000_16064.append screenA100000Block16064_16128

def screenA100000Rows15872_16128 : List CellEndpoint := screenA100000Rows15872_16000++screenA100000Rows16000_16128
theorem screenA100000Block15872_16128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15872 screenA100000Boundary16128 screenA100000Rows15872_16128 :=
  screenA100000Block15872_16000.append screenA100000Block16000_16128

end V8.RealModel.ScreenGrid
