import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data09984

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows09984_10016 : List CellEndpoint := screenExample100000Rows09984_10016

theorem screenA100000Block09984_10016 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09984 screenA100000Boundary10016 screenA100000Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block09984_10016.quantiles
  · exact screenExample100000Block09984_10016.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10016_10048 : List CellEndpoint := screenExample100000Rows10016_10048

theorem screenA100000Block10016_10048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10016 screenA100000Boundary10048 screenA100000Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10016_10048.quantiles
  · exact screenExample100000Block10016_10048.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10048_10080 : List CellEndpoint := screenExample100000Rows10048_10080

theorem screenA100000Block10048_10080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10048 screenA100000Boundary10080 screenA100000Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10048_10080.quantiles
  · exact screenExample100000Block10048_10080.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10080_10112 : List CellEndpoint := screenExample100000Rows10080_10112

theorem screenA100000Block10080_10112 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10080 screenA100000Boundary10112 screenA100000Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10080_10112.quantiles
  · exact screenExample100000Block10080_10112.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10112_10144 : List CellEndpoint := screenExample100000Rows10112_10144

theorem screenA100000Block10112_10144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10112 screenA100000Boundary10144 screenA100000Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10112_10144.quantiles
  · exact screenExample100000Block10112_10144.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10144_10176 : List CellEndpoint := screenExample100000Rows10144_10176

theorem screenA100000Block10144_10176 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10144 screenA100000Boundary10176 screenA100000Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10144_10176.quantiles
  · exact screenExample100000Block10144_10176.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10176_10208 : List CellEndpoint := screenExample100000Rows10176_10208

theorem screenA100000Block10176_10208 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10176 screenA100000Boundary10208 screenA100000Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10176_10208.quantiles
  · exact screenExample100000Block10176_10208.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10208_10240 : List CellEndpoint := screenExample100000Rows10208_10240

theorem screenA100000Block10208_10240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10208 screenA100000Boundary10240 screenA100000Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10208_10240.quantiles
  · exact screenExample100000Block10208_10240.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows09984_10048 : List CellEndpoint := screenA100000Rows09984_10016++screenA100000Rows10016_10048
theorem screenA100000Block09984_10048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09984 screenA100000Boundary10048 screenA100000Rows09984_10048 :=
  screenA100000Block09984_10016.append screenA100000Block10016_10048

def screenA100000Rows10048_10112 : List CellEndpoint := screenA100000Rows10048_10080++screenA100000Rows10080_10112
theorem screenA100000Block10048_10112 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10048 screenA100000Boundary10112 screenA100000Rows10048_10112 :=
  screenA100000Block10048_10080.append screenA100000Block10080_10112

def screenA100000Rows09984_10112 : List CellEndpoint := screenA100000Rows09984_10048++screenA100000Rows10048_10112
theorem screenA100000Block09984_10112 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09984 screenA100000Boundary10112 screenA100000Rows09984_10112 :=
  screenA100000Block09984_10048.append screenA100000Block10048_10112

def screenA100000Rows10112_10176 : List CellEndpoint := screenA100000Rows10112_10144++screenA100000Rows10144_10176
theorem screenA100000Block10112_10176 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10112 screenA100000Boundary10176 screenA100000Rows10112_10176 :=
  screenA100000Block10112_10144.append screenA100000Block10144_10176

def screenA100000Rows10176_10240 : List CellEndpoint := screenA100000Rows10176_10208++screenA100000Rows10208_10240
theorem screenA100000Block10176_10240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10176 screenA100000Boundary10240 screenA100000Rows10176_10240 :=
  screenA100000Block10176_10208.append screenA100000Block10208_10240

def screenA100000Rows10112_10240 : List CellEndpoint := screenA100000Rows10112_10176++screenA100000Rows10176_10240
theorem screenA100000Block10112_10240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10112 screenA100000Boundary10240 screenA100000Rows10112_10240 :=
  screenA100000Block10112_10176.append screenA100000Block10176_10240

def screenA100000Rows09984_10240 : List CellEndpoint := screenA100000Rows09984_10112++screenA100000Rows10112_10240
theorem screenA100000Block09984_10240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09984 screenA100000Boundary10240 screenA100000Rows09984_10240 :=
  screenA100000Block09984_10112.append screenA100000Block10112_10240

end V8.RealModel.ScreenGrid
