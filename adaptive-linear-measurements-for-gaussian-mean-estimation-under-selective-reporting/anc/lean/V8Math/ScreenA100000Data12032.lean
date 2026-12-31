import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data12032

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows12032_12064 : List CellEndpoint := screenExample100000Rows12032_12064

theorem screenA100000Block12032_12064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12032 screenA100000Boundary12064 screenA100000Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12032_12064.quantiles
  · exact screenExample100000Block12032_12064.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12064_12096 : List CellEndpoint := screenExample100000Rows12064_12096

theorem screenA100000Block12064_12096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12064 screenA100000Boundary12096 screenA100000Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12064_12096.quantiles
  · exact screenExample100000Block12064_12096.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12096_12128 : List CellEndpoint := screenExample100000Rows12096_12128

theorem screenA100000Block12096_12128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12096 screenA100000Boundary12128 screenA100000Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12096_12128.quantiles
  · exact screenExample100000Block12096_12128.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12128_12160 : List CellEndpoint := screenExample100000Rows12128_12160

theorem screenA100000Block12128_12160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12128 screenA100000Boundary12160 screenA100000Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12128_12160.quantiles
  · exact screenExample100000Block12128_12160.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12160_12192 : List CellEndpoint := screenExample100000Rows12160_12192

theorem screenA100000Block12160_12192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12160 screenA100000Boundary12192 screenA100000Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12160_12192.quantiles
  · exact screenExample100000Block12160_12192.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12192_12224 : List CellEndpoint := screenExample100000Rows12192_12224

theorem screenA100000Block12192_12224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12192 screenA100000Boundary12224 screenA100000Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12192_12224.quantiles
  · exact screenExample100000Block12192_12224.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12224_12256 : List CellEndpoint := screenExample100000Rows12224_12256

theorem screenA100000Block12224_12256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12224 screenA100000Boundary12256 screenA100000Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12224_12256.quantiles
  · exact screenExample100000Block12224_12256.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12256_12288 : List CellEndpoint := screenExample100000Rows12256_12288

theorem screenA100000Block12256_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12256 screenA100000Boundary12288 screenA100000Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block12256_12288.quantiles
  · exact screenExample100000Block12256_12288.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows12032_12096 : List CellEndpoint := screenA100000Rows12032_12064++screenA100000Rows12064_12096
theorem screenA100000Block12032_12096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12032 screenA100000Boundary12096 screenA100000Rows12032_12096 :=
  screenA100000Block12032_12064.append screenA100000Block12064_12096

def screenA100000Rows12096_12160 : List CellEndpoint := screenA100000Rows12096_12128++screenA100000Rows12128_12160
theorem screenA100000Block12096_12160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12096 screenA100000Boundary12160 screenA100000Rows12096_12160 :=
  screenA100000Block12096_12128.append screenA100000Block12128_12160

def screenA100000Rows12032_12160 : List CellEndpoint := screenA100000Rows12032_12096++screenA100000Rows12096_12160
theorem screenA100000Block12032_12160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12032 screenA100000Boundary12160 screenA100000Rows12032_12160 :=
  screenA100000Block12032_12096.append screenA100000Block12096_12160

def screenA100000Rows12160_12224 : List CellEndpoint := screenA100000Rows12160_12192++screenA100000Rows12192_12224
theorem screenA100000Block12160_12224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12160 screenA100000Boundary12224 screenA100000Rows12160_12224 :=
  screenA100000Block12160_12192.append screenA100000Block12192_12224

def screenA100000Rows12224_12288 : List CellEndpoint := screenA100000Rows12224_12256++screenA100000Rows12256_12288
theorem screenA100000Block12224_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12224 screenA100000Boundary12288 screenA100000Rows12224_12288 :=
  screenA100000Block12224_12256.append screenA100000Block12256_12288

def screenA100000Rows12160_12288 : List CellEndpoint := screenA100000Rows12160_12224++screenA100000Rows12224_12288
theorem screenA100000Block12160_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12160 screenA100000Boundary12288 screenA100000Rows12160_12288 :=
  screenA100000Block12160_12224.append screenA100000Block12224_12288

def screenA100000Rows12032_12288 : List CellEndpoint := screenA100000Rows12032_12160++screenA100000Rows12160_12288
theorem screenA100000Block12032_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12032 screenA100000Boundary12288 screenA100000Rows12032_12288 :=
  screenA100000Block12032_12160.append screenA100000Block12160_12288

end V8.RealModel.ScreenGrid
