import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data01024

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows01024_01056 : List CellEndpoint := screenExample100000Rows01024_01056

theorem screenA100000Block01024_01056 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01024 screenA100000Boundary01056 screenA100000Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01024_01056.quantiles
  · exact screenExample100000Block01024_01056.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01056_01088 : List CellEndpoint := screenExample100000Rows01056_01088

theorem screenA100000Block01056_01088 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01056 screenA100000Boundary01088 screenA100000Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01056_01088.quantiles
  · exact screenExample100000Block01056_01088.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01088_01120 : List CellEndpoint := screenExample100000Rows01088_01120

theorem screenA100000Block01088_01120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01088 screenA100000Boundary01120 screenA100000Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01088_01120.quantiles
  · exact screenExample100000Block01088_01120.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01120_01152 : List CellEndpoint := screenExample100000Rows01120_01152

theorem screenA100000Block01120_01152 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01120 screenA100000Boundary01152 screenA100000Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01120_01152.quantiles
  · exact screenExample100000Block01120_01152.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01152_01184 : List CellEndpoint := screenExample100000Rows01152_01184

theorem screenA100000Block01152_01184 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01152 screenA100000Boundary01184 screenA100000Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01152_01184.quantiles
  · exact screenExample100000Block01152_01184.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01184_01216 : List CellEndpoint := screenExample100000Rows01184_01216

theorem screenA100000Block01184_01216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01184 screenA100000Boundary01216 screenA100000Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01184_01216.quantiles
  · exact screenExample100000Block01184_01216.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01216_01248 : List CellEndpoint := screenExample100000Rows01216_01248

theorem screenA100000Block01216_01248 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01216 screenA100000Boundary01248 screenA100000Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01216_01248.quantiles
  · exact screenExample100000Block01216_01248.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01248_01280 : List CellEndpoint := screenExample100000Rows01248_01280

theorem screenA100000Block01248_01280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01248 screenA100000Boundary01280 screenA100000Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block01248_01280.quantiles
  · exact screenExample100000Block01248_01280.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows01024_01088 : List CellEndpoint := screenA100000Rows01024_01056++screenA100000Rows01056_01088
theorem screenA100000Block01024_01088 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01024 screenA100000Boundary01088 screenA100000Rows01024_01088 :=
  screenA100000Block01024_01056.append screenA100000Block01056_01088

def screenA100000Rows01088_01152 : List CellEndpoint := screenA100000Rows01088_01120++screenA100000Rows01120_01152
theorem screenA100000Block01088_01152 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01088 screenA100000Boundary01152 screenA100000Rows01088_01152 :=
  screenA100000Block01088_01120.append screenA100000Block01120_01152

def screenA100000Rows01024_01152 : List CellEndpoint := screenA100000Rows01024_01088++screenA100000Rows01088_01152
theorem screenA100000Block01024_01152 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01024 screenA100000Boundary01152 screenA100000Rows01024_01152 :=
  screenA100000Block01024_01088.append screenA100000Block01088_01152

def screenA100000Rows01152_01216 : List CellEndpoint := screenA100000Rows01152_01184++screenA100000Rows01184_01216
theorem screenA100000Block01152_01216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01152 screenA100000Boundary01216 screenA100000Rows01152_01216 :=
  screenA100000Block01152_01184.append screenA100000Block01184_01216

def screenA100000Rows01216_01280 : List CellEndpoint := screenA100000Rows01216_01248++screenA100000Rows01248_01280
theorem screenA100000Block01216_01280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01216 screenA100000Boundary01280 screenA100000Rows01216_01280 :=
  screenA100000Block01216_01248.append screenA100000Block01248_01280

def screenA100000Rows01152_01280 : List CellEndpoint := screenA100000Rows01152_01216++screenA100000Rows01216_01280
theorem screenA100000Block01152_01280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01152 screenA100000Boundary01280 screenA100000Rows01152_01280 :=
  screenA100000Block01152_01216.append screenA100000Block01216_01280

def screenA100000Rows01024_01280 : List CellEndpoint := screenA100000Rows01024_01152++screenA100000Rows01152_01280
theorem screenA100000Block01024_01280 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01024 screenA100000Boundary01280 screenA100000Rows01024_01280 :=
  screenA100000Block01024_01152.append screenA100000Block01152_01280

end V8.RealModel.ScreenGrid
