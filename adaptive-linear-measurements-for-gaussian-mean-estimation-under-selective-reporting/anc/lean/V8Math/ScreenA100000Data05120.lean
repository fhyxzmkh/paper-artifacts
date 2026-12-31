import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data05120

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows05120_05152 : List CellEndpoint := screenExample100000Rows05120_05152

theorem screenA100000Block05120_05152 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05120 screenA100000Boundary05152 screenA100000Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05120_05152.quantiles
  · exact screenExample100000Block05120_05152.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05152_05184 : List CellEndpoint := screenExample100000Rows05152_05184

theorem screenA100000Block05152_05184 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05152 screenA100000Boundary05184 screenA100000Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05152_05184.quantiles
  · exact screenExample100000Block05152_05184.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05184_05216 : List CellEndpoint := screenExample100000Rows05184_05216

theorem screenA100000Block05184_05216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05184 screenA100000Boundary05216 screenA100000Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05184_05216.quantiles
  · exact screenExample100000Block05184_05216.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05216_05248 : List CellEndpoint := screenExample100000Rows05216_05248

theorem screenA100000Block05216_05248 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05216 screenA100000Boundary05248 screenA100000Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05216_05248.quantiles
  · exact screenExample100000Block05216_05248.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05248_05280 : List CellEndpoint := screenExample100000Rows05248_05280

theorem screenA100000Block05248_05280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05248 screenA100000Boundary05280 screenA100000Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05248_05280.quantiles
  · exact screenExample100000Block05248_05280.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05280_05312 : List CellEndpoint := screenExample100000Rows05280_05312

theorem screenA100000Block05280_05312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05280 screenA100000Boundary05312 screenA100000Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05280_05312.quantiles
  · exact screenExample100000Block05280_05312.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05312_05344 : List CellEndpoint := screenExample100000Rows05312_05344

theorem screenA100000Block05312_05344 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05312 screenA100000Boundary05344 screenA100000Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05312_05344.quantiles
  · exact screenExample100000Block05312_05344.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05344_05376 : List CellEndpoint := screenExample100000Rows05344_05376

theorem screenA100000Block05344_05376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05344 screenA100000Boundary05376 screenA100000Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05344_05376.quantiles
  · exact screenExample100000Block05344_05376.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05120_05184 : List CellEndpoint := screenA100000Rows05120_05152++screenA100000Rows05152_05184
theorem screenA100000Block05120_05184 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05120 screenA100000Boundary05184 screenA100000Rows05120_05184 :=
  screenA100000Block05120_05152.append screenA100000Block05152_05184

def screenA100000Rows05184_05248 : List CellEndpoint := screenA100000Rows05184_05216++screenA100000Rows05216_05248
theorem screenA100000Block05184_05248 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05184 screenA100000Boundary05248 screenA100000Rows05184_05248 :=
  screenA100000Block05184_05216.append screenA100000Block05216_05248

def screenA100000Rows05120_05248 : List CellEndpoint := screenA100000Rows05120_05184++screenA100000Rows05184_05248
theorem screenA100000Block05120_05248 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05120 screenA100000Boundary05248 screenA100000Rows05120_05248 :=
  screenA100000Block05120_05184.append screenA100000Block05184_05248

def screenA100000Rows05248_05312 : List CellEndpoint := screenA100000Rows05248_05280++screenA100000Rows05280_05312
theorem screenA100000Block05248_05312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05248 screenA100000Boundary05312 screenA100000Rows05248_05312 :=
  screenA100000Block05248_05280.append screenA100000Block05280_05312

def screenA100000Rows05312_05376 : List CellEndpoint := screenA100000Rows05312_05344++screenA100000Rows05344_05376
theorem screenA100000Block05312_05376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05312 screenA100000Boundary05376 screenA100000Rows05312_05376 :=
  screenA100000Block05312_05344.append screenA100000Block05344_05376

def screenA100000Rows05248_05376 : List CellEndpoint := screenA100000Rows05248_05312++screenA100000Rows05312_05376
theorem screenA100000Block05248_05376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05248 screenA100000Boundary05376 screenA100000Rows05248_05376 :=
  screenA100000Block05248_05312.append screenA100000Block05312_05376

def screenA100000Rows05120_05376 : List CellEndpoint := screenA100000Rows05120_05248++screenA100000Rows05248_05376
theorem screenA100000Block05120_05376 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05120 screenA100000Boundary05376 screenA100000Rows05120_05376 :=
  screenA100000Block05120_05248.append screenA100000Block05248_05376

end V8.RealModel.ScreenGrid
