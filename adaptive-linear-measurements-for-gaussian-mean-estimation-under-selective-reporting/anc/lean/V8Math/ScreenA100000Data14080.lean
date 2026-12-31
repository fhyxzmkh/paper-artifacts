import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data14080

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows14080_14112 : List CellEndpoint := screenExample100000Rows14080_14112

theorem screenA100000Block14080_14112 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14080 screenA100000Boundary14112 screenA100000Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14080_14112.quantiles
  · exact screenExample100000Block14080_14112.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14112_14144 : List CellEndpoint := screenExample100000Rows14112_14144

theorem screenA100000Block14112_14144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14112 screenA100000Boundary14144 screenA100000Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14112_14144.quantiles
  · exact screenExample100000Block14112_14144.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14144_14176 : List CellEndpoint := screenExample100000Rows14144_14176

theorem screenA100000Block14144_14176 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14144 screenA100000Boundary14176 screenA100000Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14144_14176.quantiles
  · exact screenExample100000Block14144_14176.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14176_14208 : List CellEndpoint := screenExample100000Rows14176_14208

theorem screenA100000Block14176_14208 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14176 screenA100000Boundary14208 screenA100000Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14176_14208.quantiles
  · exact screenExample100000Block14176_14208.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14208_14240 : List CellEndpoint := screenExample100000Rows14208_14240

theorem screenA100000Block14208_14240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14208 screenA100000Boundary14240 screenA100000Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14208_14240.quantiles
  · exact screenExample100000Block14208_14240.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14240_14272 : List CellEndpoint := screenExample100000Rows14240_14272

theorem screenA100000Block14240_14272 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14240 screenA100000Boundary14272 screenA100000Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14240_14272.quantiles
  · exact screenExample100000Block14240_14272.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14272_14304 : List CellEndpoint := screenExample100000Rows14272_14304

theorem screenA100000Block14272_14304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14272 screenA100000Boundary14304 screenA100000Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14272_14304.quantiles
  · exact screenExample100000Block14272_14304.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14304_14336 : List CellEndpoint := screenExample100000Rows14304_14336

theorem screenA100000Block14304_14336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14304 screenA100000Boundary14336 screenA100000Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block14304_14336.quantiles
  · exact screenExample100000Block14304_14336.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows14080_14144 : List CellEndpoint := screenA100000Rows14080_14112++screenA100000Rows14112_14144
theorem screenA100000Block14080_14144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14080 screenA100000Boundary14144 screenA100000Rows14080_14144 :=
  screenA100000Block14080_14112.append screenA100000Block14112_14144

def screenA100000Rows14144_14208 : List CellEndpoint := screenA100000Rows14144_14176++screenA100000Rows14176_14208
theorem screenA100000Block14144_14208 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14144 screenA100000Boundary14208 screenA100000Rows14144_14208 :=
  screenA100000Block14144_14176.append screenA100000Block14176_14208

def screenA100000Rows14080_14208 : List CellEndpoint := screenA100000Rows14080_14144++screenA100000Rows14144_14208
theorem screenA100000Block14080_14208 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14080 screenA100000Boundary14208 screenA100000Rows14080_14208 :=
  screenA100000Block14080_14144.append screenA100000Block14144_14208

def screenA100000Rows14208_14272 : List CellEndpoint := screenA100000Rows14208_14240++screenA100000Rows14240_14272
theorem screenA100000Block14208_14272 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14208 screenA100000Boundary14272 screenA100000Rows14208_14272 :=
  screenA100000Block14208_14240.append screenA100000Block14240_14272

def screenA100000Rows14272_14336 : List CellEndpoint := screenA100000Rows14272_14304++screenA100000Rows14304_14336
theorem screenA100000Block14272_14336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14272 screenA100000Boundary14336 screenA100000Rows14272_14336 :=
  screenA100000Block14272_14304.append screenA100000Block14304_14336

def screenA100000Rows14208_14336 : List CellEndpoint := screenA100000Rows14208_14272++screenA100000Rows14272_14336
theorem screenA100000Block14208_14336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14208 screenA100000Boundary14336 screenA100000Rows14208_14336 :=
  screenA100000Block14208_14272.append screenA100000Block14272_14336

def screenA100000Rows14080_14336 : List CellEndpoint := screenA100000Rows14080_14208++screenA100000Rows14208_14336
theorem screenA100000Block14080_14336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14080 screenA100000Boundary14336 screenA100000Rows14080_14336 :=
  screenA100000Block14080_14208.append screenA100000Block14208_14336

end V8.RealModel.ScreenGrid
