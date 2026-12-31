import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data04864

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows04864_04896 : List CellEndpoint := screenExample100000Rows04864_04896

theorem screenA100000Block04864_04896 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04864 screenA100000Boundary04896 screenA100000Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04864_04896.quantiles
  · exact screenExample100000Block04864_04896.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04896_04928 : List CellEndpoint := screenExample100000Rows04896_04928

theorem screenA100000Block04896_04928 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04896 screenA100000Boundary04928 screenA100000Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04896_04928.quantiles
  · exact screenExample100000Block04896_04928.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04928_04960 : List CellEndpoint := screenExample100000Rows04928_04960

theorem screenA100000Block04928_04960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04928 screenA100000Boundary04960 screenA100000Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04928_04960.quantiles
  · exact screenExample100000Block04928_04960.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04960_04992 : List CellEndpoint := screenExample100000Rows04960_04992

theorem screenA100000Block04960_04992 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04960 screenA100000Boundary04992 screenA100000Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04960_04992.quantiles
  · exact screenExample100000Block04960_04992.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04992_05024 : List CellEndpoint := screenExample100000Rows04992_05024

theorem screenA100000Block04992_05024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04992 screenA100000Boundary05024 screenA100000Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04992_05024.quantiles
  · exact screenExample100000Block04992_05024.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05024_05056 : List CellEndpoint := screenExample100000Rows05024_05056

theorem screenA100000Block05024_05056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05024 screenA100000Boundary05056 screenA100000Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05024_05056.quantiles
  · exact screenExample100000Block05024_05056.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05056_05088 : List CellEndpoint := screenExample100000Rows05056_05088

theorem screenA100000Block05056_05088 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05056 screenA100000Boundary05088 screenA100000Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05056_05088.quantiles
  · exact screenExample100000Block05056_05088.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05088_05120 : List CellEndpoint := screenExample100000Rows05088_05120

theorem screenA100000Block05088_05120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05088 screenA100000Boundary05120 screenA100000Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05088_05120.quantiles
  · exact screenExample100000Block05088_05120.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04864_04928 : List CellEndpoint := screenA100000Rows04864_04896++screenA100000Rows04896_04928
theorem screenA100000Block04864_04928 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04864 screenA100000Boundary04928 screenA100000Rows04864_04928 :=
  screenA100000Block04864_04896.append screenA100000Block04896_04928

def screenA100000Rows04928_04992 : List CellEndpoint := screenA100000Rows04928_04960++screenA100000Rows04960_04992
theorem screenA100000Block04928_04992 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04928 screenA100000Boundary04992 screenA100000Rows04928_04992 :=
  screenA100000Block04928_04960.append screenA100000Block04960_04992

def screenA100000Rows04864_04992 : List CellEndpoint := screenA100000Rows04864_04928++screenA100000Rows04928_04992
theorem screenA100000Block04864_04992 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04864 screenA100000Boundary04992 screenA100000Rows04864_04992 :=
  screenA100000Block04864_04928.append screenA100000Block04928_04992

def screenA100000Rows04992_05056 : List CellEndpoint := screenA100000Rows04992_05024++screenA100000Rows05024_05056
theorem screenA100000Block04992_05056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04992 screenA100000Boundary05056 screenA100000Rows04992_05056 :=
  screenA100000Block04992_05024.append screenA100000Block05024_05056

def screenA100000Rows05056_05120 : List CellEndpoint := screenA100000Rows05056_05088++screenA100000Rows05088_05120
theorem screenA100000Block05056_05120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05056 screenA100000Boundary05120 screenA100000Rows05056_05120 :=
  screenA100000Block05056_05088.append screenA100000Block05088_05120

def screenA100000Rows04992_05120 : List CellEndpoint := screenA100000Rows04992_05056++screenA100000Rows05056_05120
theorem screenA100000Block04992_05120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04992 screenA100000Boundary05120 screenA100000Rows04992_05120 :=
  screenA100000Block04992_05056.append screenA100000Block05056_05120

def screenA100000Rows04864_05120 : List CellEndpoint := screenA100000Rows04864_04992++screenA100000Rows04992_05120
theorem screenA100000Block04864_05120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04864 screenA100000Boundary05120 screenA100000Rows04864_05120 :=
  screenA100000Block04864_04992.append screenA100000Block04992_05120

end V8.RealModel.ScreenGrid
