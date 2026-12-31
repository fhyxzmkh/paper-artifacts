import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data07936

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows07936_07968 : List CellEndpoint := screenExample100000Rows07936_07968

theorem screenA100000Block07936_07968 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07936 screenA100000Boundary07968 screenA100000Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07936_07968.quantiles
  · exact screenExample100000Block07936_07968.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07968_08000 : List CellEndpoint := screenExample100000Rows07968_08000

theorem screenA100000Block07968_08000 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07968 screenA100000Boundary08000 screenA100000Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07968_08000.quantiles
  · exact screenExample100000Block07968_08000.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08000_08032 : List CellEndpoint := screenExample100000Rows08000_08032

theorem screenA100000Block08000_08032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08000 screenA100000Boundary08032 screenA100000Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08000_08032.quantiles
  · exact screenExample100000Block08000_08032.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08032_08064 : List CellEndpoint := screenExample100000Rows08032_08064

theorem screenA100000Block08032_08064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08032 screenA100000Boundary08064 screenA100000Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08032_08064.quantiles
  · exact screenExample100000Block08032_08064.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08064_08096 : List CellEndpoint := screenExample100000Rows08064_08096

theorem screenA100000Block08064_08096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08064 screenA100000Boundary08096 screenA100000Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08064_08096.quantiles
  · exact screenExample100000Block08064_08096.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08096_08128 : List CellEndpoint := screenExample100000Rows08096_08128

theorem screenA100000Block08096_08128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08096 screenA100000Boundary08128 screenA100000Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08096_08128.quantiles
  · exact screenExample100000Block08096_08128.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08128_08160 : List CellEndpoint := screenExample100000Rows08128_08160

theorem screenA100000Block08128_08160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08128 screenA100000Boundary08160 screenA100000Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08128_08160.quantiles
  · exact screenExample100000Block08128_08160.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows08160_08192 : List CellEndpoint := screenExample100000Rows08160_08192

theorem screenA100000Block08160_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08160 screenA100000Boundary08192 screenA100000Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block08160_08192.quantiles
  · exact screenExample100000Block08160_08192.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07936_08000 : List CellEndpoint := screenA100000Rows07936_07968++screenA100000Rows07968_08000
theorem screenA100000Block07936_08000 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07936 screenA100000Boundary08000 screenA100000Rows07936_08000 :=
  screenA100000Block07936_07968.append screenA100000Block07968_08000

def screenA100000Rows08000_08064 : List CellEndpoint := screenA100000Rows08000_08032++screenA100000Rows08032_08064
theorem screenA100000Block08000_08064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08000 screenA100000Boundary08064 screenA100000Rows08000_08064 :=
  screenA100000Block08000_08032.append screenA100000Block08032_08064

def screenA100000Rows07936_08064 : List CellEndpoint := screenA100000Rows07936_08000++screenA100000Rows08000_08064
theorem screenA100000Block07936_08064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07936 screenA100000Boundary08064 screenA100000Rows07936_08064 :=
  screenA100000Block07936_08000.append screenA100000Block08000_08064

def screenA100000Rows08064_08128 : List CellEndpoint := screenA100000Rows08064_08096++screenA100000Rows08096_08128
theorem screenA100000Block08064_08128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08064 screenA100000Boundary08128 screenA100000Rows08064_08128 :=
  screenA100000Block08064_08096.append screenA100000Block08096_08128

def screenA100000Rows08128_08192 : List CellEndpoint := screenA100000Rows08128_08160++screenA100000Rows08160_08192
theorem screenA100000Block08128_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08128 screenA100000Boundary08192 screenA100000Rows08128_08192 :=
  screenA100000Block08128_08160.append screenA100000Block08160_08192

def screenA100000Rows08064_08192 : List CellEndpoint := screenA100000Rows08064_08128++screenA100000Rows08128_08192
theorem screenA100000Block08064_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08064 screenA100000Boundary08192 screenA100000Rows08064_08192 :=
  screenA100000Block08064_08128.append screenA100000Block08128_08192

def screenA100000Rows07936_08192 : List CellEndpoint := screenA100000Rows07936_08064++screenA100000Rows08064_08192
theorem screenA100000Block07936_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07936 screenA100000Boundary08192 screenA100000Rows07936_08192 :=
  screenA100000Block07936_08064.append screenA100000Block08064_08192

end V8.RealModel.ScreenGrid
