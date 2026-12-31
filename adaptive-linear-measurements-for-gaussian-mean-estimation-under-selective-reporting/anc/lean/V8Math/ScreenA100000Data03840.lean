import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data03840

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows03840_03872 : List CellEndpoint := screenExample100000Rows03840_03872

theorem screenA100000Block03840_03872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03840 screenA100000Boundary03872 screenA100000Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03840_03872.quantiles
  · exact screenExample100000Block03840_03872.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03872_03904 : List CellEndpoint := screenExample100000Rows03872_03904

theorem screenA100000Block03872_03904 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03872 screenA100000Boundary03904 screenA100000Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03872_03904.quantiles
  · exact screenExample100000Block03872_03904.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03904_03936 : List CellEndpoint := screenExample100000Rows03904_03936

theorem screenA100000Block03904_03936 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03904 screenA100000Boundary03936 screenA100000Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03904_03936.quantiles
  · exact screenExample100000Block03904_03936.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03936_03968 : List CellEndpoint := screenExample100000Rows03936_03968

theorem screenA100000Block03936_03968 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03936 screenA100000Boundary03968 screenA100000Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03936_03968.quantiles
  · exact screenExample100000Block03936_03968.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03968_04000 : List CellEndpoint := screenExample100000Rows03968_04000

theorem screenA100000Block03968_04000 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03968 screenA100000Boundary04000 screenA100000Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block03968_04000.quantiles
  · exact screenExample100000Block03968_04000.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04000_04032 : List CellEndpoint := screenExample100000Rows04000_04032

theorem screenA100000Block04000_04032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04000 screenA100000Boundary04032 screenA100000Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04000_04032.quantiles
  · exact screenExample100000Block04000_04032.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04032_04064 : List CellEndpoint := screenExample100000Rows04032_04064

theorem screenA100000Block04032_04064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04032 screenA100000Boundary04064 screenA100000Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04032_04064.quantiles
  · exact screenExample100000Block04032_04064.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04064_04096 : List CellEndpoint := screenExample100000Rows04064_04096

theorem screenA100000Block04064_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04064 screenA100000Boundary04096 screenA100000Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04064_04096.quantiles
  · exact screenExample100000Block04064_04096.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows03840_03904 : List CellEndpoint := screenA100000Rows03840_03872++screenA100000Rows03872_03904
theorem screenA100000Block03840_03904 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03840 screenA100000Boundary03904 screenA100000Rows03840_03904 :=
  screenA100000Block03840_03872.append screenA100000Block03872_03904

def screenA100000Rows03904_03968 : List CellEndpoint := screenA100000Rows03904_03936++screenA100000Rows03936_03968
theorem screenA100000Block03904_03968 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03904 screenA100000Boundary03968 screenA100000Rows03904_03968 :=
  screenA100000Block03904_03936.append screenA100000Block03936_03968

def screenA100000Rows03840_03968 : List CellEndpoint := screenA100000Rows03840_03904++screenA100000Rows03904_03968
theorem screenA100000Block03840_03968 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03840 screenA100000Boundary03968 screenA100000Rows03840_03968 :=
  screenA100000Block03840_03904.append screenA100000Block03904_03968

def screenA100000Rows03968_04032 : List CellEndpoint := screenA100000Rows03968_04000++screenA100000Rows04000_04032
theorem screenA100000Block03968_04032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03968 screenA100000Boundary04032 screenA100000Rows03968_04032 :=
  screenA100000Block03968_04000.append screenA100000Block04000_04032

def screenA100000Rows04032_04096 : List CellEndpoint := screenA100000Rows04032_04064++screenA100000Rows04064_04096
theorem screenA100000Block04032_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04032 screenA100000Boundary04096 screenA100000Rows04032_04096 :=
  screenA100000Block04032_04064.append screenA100000Block04064_04096

def screenA100000Rows03968_04096 : List CellEndpoint := screenA100000Rows03968_04032++screenA100000Rows04032_04096
theorem screenA100000Block03968_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03968 screenA100000Boundary04096 screenA100000Rows03968_04096 :=
  screenA100000Block03968_04032.append screenA100000Block04032_04096

def screenA100000Rows03840_04096 : List CellEndpoint := screenA100000Rows03840_03968++screenA100000Rows03968_04096
theorem screenA100000Block03840_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03840 screenA100000Boundary04096 screenA100000Rows03840_04096 :=
  screenA100000Block03840_03968.append screenA100000Block03968_04096

end V8.RealModel.ScreenGrid
