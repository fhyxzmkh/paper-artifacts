import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data04096

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows04096_04128 : List CellEndpoint := screenExample100000Rows04096_04128

theorem screenA100000Block04096_04128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary04128 screenA100000Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04096_04128.quantiles
  · exact screenExample100000Block04096_04128.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04128_04160 : List CellEndpoint := screenExample100000Rows04128_04160

theorem screenA100000Block04128_04160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04128 screenA100000Boundary04160 screenA100000Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04128_04160.quantiles
  · exact screenExample100000Block04128_04160.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04160_04192 : List CellEndpoint := screenExample100000Rows04160_04192

theorem screenA100000Block04160_04192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04160 screenA100000Boundary04192 screenA100000Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04160_04192.quantiles
  · exact screenExample100000Block04160_04192.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04192_04224 : List CellEndpoint := screenExample100000Rows04192_04224

theorem screenA100000Block04192_04224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04192 screenA100000Boundary04224 screenA100000Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04192_04224.quantiles
  · exact screenExample100000Block04192_04224.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04224_04256 : List CellEndpoint := screenExample100000Rows04224_04256

theorem screenA100000Block04224_04256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04224 screenA100000Boundary04256 screenA100000Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04224_04256.quantiles
  · exact screenExample100000Block04224_04256.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04256_04288 : List CellEndpoint := screenExample100000Rows04256_04288

theorem screenA100000Block04256_04288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04256 screenA100000Boundary04288 screenA100000Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04256_04288.quantiles
  · exact screenExample100000Block04256_04288.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04288_04320 : List CellEndpoint := screenExample100000Rows04288_04320

theorem screenA100000Block04288_04320 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04288 screenA100000Boundary04320 screenA100000Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04288_04320.quantiles
  · exact screenExample100000Block04288_04320.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04320_04352 : List CellEndpoint := screenExample100000Rows04320_04352

theorem screenA100000Block04320_04352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04320 screenA100000Boundary04352 screenA100000Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04320_04352.quantiles
  · exact screenExample100000Block04320_04352.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04096_04160 : List CellEndpoint := screenA100000Rows04096_04128++screenA100000Rows04128_04160
theorem screenA100000Block04096_04160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary04160 screenA100000Rows04096_04160 :=
  screenA100000Block04096_04128.append screenA100000Block04128_04160

def screenA100000Rows04160_04224 : List CellEndpoint := screenA100000Rows04160_04192++screenA100000Rows04192_04224
theorem screenA100000Block04160_04224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04160 screenA100000Boundary04224 screenA100000Rows04160_04224 :=
  screenA100000Block04160_04192.append screenA100000Block04192_04224

def screenA100000Rows04096_04224 : List CellEndpoint := screenA100000Rows04096_04160++screenA100000Rows04160_04224
theorem screenA100000Block04096_04224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary04224 screenA100000Rows04096_04224 :=
  screenA100000Block04096_04160.append screenA100000Block04160_04224

def screenA100000Rows04224_04288 : List CellEndpoint := screenA100000Rows04224_04256++screenA100000Rows04256_04288
theorem screenA100000Block04224_04288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04224 screenA100000Boundary04288 screenA100000Rows04224_04288 :=
  screenA100000Block04224_04256.append screenA100000Block04256_04288

def screenA100000Rows04288_04352 : List CellEndpoint := screenA100000Rows04288_04320++screenA100000Rows04320_04352
theorem screenA100000Block04288_04352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04288 screenA100000Boundary04352 screenA100000Rows04288_04352 :=
  screenA100000Block04288_04320.append screenA100000Block04320_04352

def screenA100000Rows04224_04352 : List CellEndpoint := screenA100000Rows04224_04288++screenA100000Rows04288_04352
theorem screenA100000Block04224_04352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04224 screenA100000Boundary04352 screenA100000Rows04224_04352 :=
  screenA100000Block04224_04288.append screenA100000Block04288_04352

def screenA100000Rows04096_04352 : List CellEndpoint := screenA100000Rows04096_04224++screenA100000Rows04224_04352
theorem screenA100000Block04096_04352 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary04352 screenA100000Rows04096_04352 :=
  screenA100000Block04096_04224.append screenA100000Block04224_04352

end V8.RealModel.ScreenGrid
