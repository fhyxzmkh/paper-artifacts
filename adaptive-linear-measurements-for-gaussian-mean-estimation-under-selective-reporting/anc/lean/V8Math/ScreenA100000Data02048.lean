import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data02048

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows02048_02080 : List CellEndpoint := screenExample100000Rows02048_02080

theorem screenA100000Block02048_02080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02048 screenA100000Boundary02080 screenA100000Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02048_02080.quantiles
  · exact screenExample100000Block02048_02080.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02080_02112 : List CellEndpoint := screenExample100000Rows02080_02112

theorem screenA100000Block02080_02112 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02080 screenA100000Boundary02112 screenA100000Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02080_02112.quantiles
  · exact screenExample100000Block02080_02112.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02112_02144 : List CellEndpoint := screenExample100000Rows02112_02144

theorem screenA100000Block02112_02144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02112 screenA100000Boundary02144 screenA100000Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02112_02144.quantiles
  · exact screenExample100000Block02112_02144.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02144_02176 : List CellEndpoint := screenExample100000Rows02144_02176

theorem screenA100000Block02144_02176 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02144 screenA100000Boundary02176 screenA100000Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02144_02176.quantiles
  · exact screenExample100000Block02144_02176.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02176_02208 : List CellEndpoint := screenExample100000Rows02176_02208

theorem screenA100000Block02176_02208 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02176 screenA100000Boundary02208 screenA100000Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02176_02208.quantiles
  · exact screenExample100000Block02176_02208.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02208_02240 : List CellEndpoint := screenExample100000Rows02208_02240

theorem screenA100000Block02208_02240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02208 screenA100000Boundary02240 screenA100000Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02208_02240.quantiles
  · exact screenExample100000Block02208_02240.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02240_02272 : List CellEndpoint := screenExample100000Rows02240_02272

theorem screenA100000Block02240_02272 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02240 screenA100000Boundary02272 screenA100000Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02240_02272.quantiles
  · exact screenExample100000Block02240_02272.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02272_02304 : List CellEndpoint := screenExample100000Rows02272_02304

theorem screenA100000Block02272_02304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02272 screenA100000Boundary02304 screenA100000Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block02272_02304.quantiles
  · exact screenExample100000Block02272_02304.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows02048_02112 : List CellEndpoint := screenA100000Rows02048_02080++screenA100000Rows02080_02112
theorem screenA100000Block02048_02112 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02048 screenA100000Boundary02112 screenA100000Rows02048_02112 :=
  screenA100000Block02048_02080.append screenA100000Block02080_02112

def screenA100000Rows02112_02176 : List CellEndpoint := screenA100000Rows02112_02144++screenA100000Rows02144_02176
theorem screenA100000Block02112_02176 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02112 screenA100000Boundary02176 screenA100000Rows02112_02176 :=
  screenA100000Block02112_02144.append screenA100000Block02144_02176

def screenA100000Rows02048_02176 : List CellEndpoint := screenA100000Rows02048_02112++screenA100000Rows02112_02176
theorem screenA100000Block02048_02176 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02048 screenA100000Boundary02176 screenA100000Rows02048_02176 :=
  screenA100000Block02048_02112.append screenA100000Block02112_02176

def screenA100000Rows02176_02240 : List CellEndpoint := screenA100000Rows02176_02208++screenA100000Rows02208_02240
theorem screenA100000Block02176_02240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02176 screenA100000Boundary02240 screenA100000Rows02176_02240 :=
  screenA100000Block02176_02208.append screenA100000Block02208_02240

def screenA100000Rows02240_02304 : List CellEndpoint := screenA100000Rows02240_02272++screenA100000Rows02272_02304
theorem screenA100000Block02240_02304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02240 screenA100000Boundary02304 screenA100000Rows02240_02304 :=
  screenA100000Block02240_02272.append screenA100000Block02272_02304

def screenA100000Rows02176_02304 : List CellEndpoint := screenA100000Rows02176_02240++screenA100000Rows02240_02304
theorem screenA100000Block02176_02304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02176 screenA100000Boundary02304 screenA100000Rows02176_02304 :=
  screenA100000Block02176_02240.append screenA100000Block02240_02304

def screenA100000Rows02048_02304 : List CellEndpoint := screenA100000Rows02048_02176++screenA100000Rows02176_02304
theorem screenA100000Block02048_02304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02048 screenA100000Boundary02304 screenA100000Rows02048_02304 :=
  screenA100000Block02048_02176.append screenA100000Block02176_02304

end V8.RealModel.ScreenGrid
