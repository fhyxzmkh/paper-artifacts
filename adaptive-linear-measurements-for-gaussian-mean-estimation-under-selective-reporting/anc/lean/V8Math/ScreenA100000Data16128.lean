import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data16128

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows16128_16160 : List CellEndpoint := screenExample100000Rows16128_16160

theorem screenA100000Block16128_16160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16128 screenA100000Boundary16160 screenA100000Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16128_16160.quantiles
  · exact screenExample100000Block16128_16160.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16160_16192 : List CellEndpoint := screenExample100000Rows16160_16192

theorem screenA100000Block16160_16192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16160 screenA100000Boundary16192 screenA100000Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16160_16192.quantiles
  · exact screenExample100000Block16160_16192.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16192_16224 : List CellEndpoint := screenExample100000Rows16192_16224

theorem screenA100000Block16192_16224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16192 screenA100000Boundary16224 screenA100000Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16192_16224.quantiles
  · exact screenExample100000Block16192_16224.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16224_16256 : List CellEndpoint := screenExample100000Rows16224_16256

theorem screenA100000Block16224_16256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16224 screenA100000Boundary16256 screenA100000Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16224_16256.quantiles
  · exact screenExample100000Block16224_16256.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16256_16288 : List CellEndpoint := screenExample100000Rows16256_16288

theorem screenA100000Block16256_16288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16256 screenA100000Boundary16288 screenA100000Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16256_16288.quantiles
  · exact screenExample100000Block16256_16288.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16288_16320 : List CellEndpoint := screenExample100000Rows16288_16320

theorem screenA100000Block16288_16320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16288 screenA100000Boundary16320 screenA100000Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16288_16320.quantiles
  · exact screenExample100000Block16288_16320.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16320_16352 : List CellEndpoint := screenExample100000Rows16320_16352

theorem screenA100000Block16320_16352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16320 screenA100000Boundary16352 screenA100000Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16320_16352.quantiles
  · exact screenExample100000Block16320_16352.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16352_16384 : List CellEndpoint := screenExample100000Rows16352_16384

theorem screenA100000Block16352_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16352 screenA100000Boundary16384 screenA100000Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block16352_16384.quantiles
  · exact screenExample100000Block16352_16384.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows16128_16192 : List CellEndpoint := screenA100000Rows16128_16160++screenA100000Rows16160_16192
theorem screenA100000Block16128_16192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16128 screenA100000Boundary16192 screenA100000Rows16128_16192 :=
  screenA100000Block16128_16160.append screenA100000Block16160_16192

def screenA100000Rows16192_16256 : List CellEndpoint := screenA100000Rows16192_16224++screenA100000Rows16224_16256
theorem screenA100000Block16192_16256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16192 screenA100000Boundary16256 screenA100000Rows16192_16256 :=
  screenA100000Block16192_16224.append screenA100000Block16224_16256

def screenA100000Rows16128_16256 : List CellEndpoint := screenA100000Rows16128_16192++screenA100000Rows16192_16256
theorem screenA100000Block16128_16256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16128 screenA100000Boundary16256 screenA100000Rows16128_16256 :=
  screenA100000Block16128_16192.append screenA100000Block16192_16256

def screenA100000Rows16256_16320 : List CellEndpoint := screenA100000Rows16256_16288++screenA100000Rows16288_16320
theorem screenA100000Block16256_16320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16256 screenA100000Boundary16320 screenA100000Rows16256_16320 :=
  screenA100000Block16256_16288.append screenA100000Block16288_16320

def screenA100000Rows16320_16384 : List CellEndpoint := screenA100000Rows16320_16352++screenA100000Rows16352_16384
theorem screenA100000Block16320_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16320 screenA100000Boundary16384 screenA100000Rows16320_16384 :=
  screenA100000Block16320_16352.append screenA100000Block16352_16384

def screenA100000Rows16256_16384 : List CellEndpoint := screenA100000Rows16256_16320++screenA100000Rows16320_16384
theorem screenA100000Block16256_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16256 screenA100000Boundary16384 screenA100000Rows16256_16384 :=
  screenA100000Block16256_16320.append screenA100000Block16320_16384

def screenA100000Rows16128_16384 : List CellEndpoint := screenA100000Rows16128_16256++screenA100000Rows16256_16384
theorem screenA100000Block16128_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary16128 screenA100000Boundary16384 screenA100000Rows16128_16384 :=
  screenA100000Block16128_16256.append screenA100000Block16256_16384

end V8.RealModel.ScreenGrid
