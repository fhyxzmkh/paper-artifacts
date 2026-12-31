import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data00000

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows00000_00032 : List CellEndpoint := screenExample100000Rows00000_00032

theorem screenA100000Block00000_00032 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary00032 screenA100000Rows00000_00032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00000_00032.quantiles
  · exact screenExample100000Block00000_00032.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00032_00064 : List CellEndpoint := screenExample100000Rows00032_00064

theorem screenA100000Block00032_00064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00032 screenA100000Boundary00064 screenA100000Rows00032_00064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00032_00064.quantiles
  · exact screenExample100000Block00032_00064.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00064_00096 : List CellEndpoint := screenExample100000Rows00064_00096

theorem screenA100000Block00064_00096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00064 screenA100000Boundary00096 screenA100000Rows00064_00096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00064_00096.quantiles
  · exact screenExample100000Block00064_00096.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00096_00128 : List CellEndpoint := screenExample100000Rows00096_00128

theorem screenA100000Block00096_00128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00096 screenA100000Boundary00128 screenA100000Rows00096_00128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00096_00128.quantiles
  · exact screenExample100000Block00096_00128.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00128_00160 : List CellEndpoint := screenExample100000Rows00128_00160

theorem screenA100000Block00128_00160 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00128 screenA100000Boundary00160 screenA100000Rows00128_00160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00128_00160.quantiles
  · exact screenExample100000Block00128_00160.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00160_00192 : List CellEndpoint := screenExample100000Rows00160_00192

theorem screenA100000Block00160_00192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00160 screenA100000Boundary00192 screenA100000Rows00160_00192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00160_00192.quantiles
  · exact screenExample100000Block00160_00192.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00192_00224 : List CellEndpoint := screenExample100000Rows00192_00224

theorem screenA100000Block00192_00224 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00192 screenA100000Boundary00224 screenA100000Rows00192_00224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00192_00224.quantiles
  · exact screenExample100000Block00192_00224.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00224_00256 : List CellEndpoint := screenExample100000Rows00224_00256

theorem screenA100000Block00224_00256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00224 screenA100000Boundary00256 screenA100000Rows00224_00256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00224_00256.quantiles
  · exact screenExample100000Block00224_00256.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00000_00064 : List CellEndpoint := screenA100000Rows00000_00032++screenA100000Rows00032_00064
theorem screenA100000Block00000_00064 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary00064 screenA100000Rows00000_00064 :=
  screenA100000Block00000_00032.append screenA100000Block00032_00064

def screenA100000Rows00064_00128 : List CellEndpoint := screenA100000Rows00064_00096++screenA100000Rows00096_00128
theorem screenA100000Block00064_00128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00064 screenA100000Boundary00128 screenA100000Rows00064_00128 :=
  screenA100000Block00064_00096.append screenA100000Block00096_00128

def screenA100000Rows00000_00128 : List CellEndpoint := screenA100000Rows00000_00064++screenA100000Rows00064_00128
theorem screenA100000Block00000_00128 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary00128 screenA100000Rows00000_00128 :=
  screenA100000Block00000_00064.append screenA100000Block00064_00128

def screenA100000Rows00128_00192 : List CellEndpoint := screenA100000Rows00128_00160++screenA100000Rows00160_00192
theorem screenA100000Block00128_00192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00128 screenA100000Boundary00192 screenA100000Rows00128_00192 :=
  screenA100000Block00128_00160.append screenA100000Block00160_00192

def screenA100000Rows00192_00256 : List CellEndpoint := screenA100000Rows00192_00224++screenA100000Rows00224_00256
theorem screenA100000Block00192_00256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00192 screenA100000Boundary00256 screenA100000Rows00192_00256 :=
  screenA100000Block00192_00224.append screenA100000Block00224_00256

def screenA100000Rows00128_00256 : List CellEndpoint := screenA100000Rows00128_00192++screenA100000Rows00192_00256
theorem screenA100000Block00128_00256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00128 screenA100000Boundary00256 screenA100000Rows00128_00256 :=
  screenA100000Block00128_00192.append screenA100000Block00192_00256

def screenA100000Rows00000_00256 : List CellEndpoint := screenA100000Rows00000_00128++screenA100000Rows00128_00256
theorem screenA100000Block00000_00256 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary00256 screenA100000Rows00000_00256 :=
  screenA100000Block00000_00128.append screenA100000Block00128_00256

end V8.RealModel.ScreenGrid
