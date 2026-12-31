import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data00768

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows00768_00800 : List CellEndpoint := screenExample100000Rows00768_00800

theorem screenA100000Block00768_00800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00768 screenA100000Boundary00800 screenA100000Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00768_00800.quantiles
  · exact screenExample100000Block00768_00800.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00800_00832 : List CellEndpoint := screenExample100000Rows00800_00832

theorem screenA100000Block00800_00832 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00800 screenA100000Boundary00832 screenA100000Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00800_00832.quantiles
  · exact screenExample100000Block00800_00832.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00832_00864 : List CellEndpoint := screenExample100000Rows00832_00864

theorem screenA100000Block00832_00864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00832 screenA100000Boundary00864 screenA100000Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00832_00864.quantiles
  · exact screenExample100000Block00832_00864.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00864_00896 : List CellEndpoint := screenExample100000Rows00864_00896

theorem screenA100000Block00864_00896 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00864 screenA100000Boundary00896 screenA100000Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00864_00896.quantiles
  · exact screenExample100000Block00864_00896.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00896_00928 : List CellEndpoint := screenExample100000Rows00896_00928

theorem screenA100000Block00896_00928 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00896 screenA100000Boundary00928 screenA100000Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00896_00928.quantiles
  · exact screenExample100000Block00896_00928.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00928_00960 : List CellEndpoint := screenExample100000Rows00928_00960

theorem screenA100000Block00928_00960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00928 screenA100000Boundary00960 screenA100000Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00928_00960.quantiles
  · exact screenExample100000Block00928_00960.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00960_00992 : List CellEndpoint := screenExample100000Rows00960_00992

theorem screenA100000Block00960_00992 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00960 screenA100000Boundary00992 screenA100000Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00960_00992.quantiles
  · exact screenExample100000Block00960_00992.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00992_01024 : List CellEndpoint := screenExample100000Rows00992_01024

theorem screenA100000Block00992_01024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00992 screenA100000Boundary01024 screenA100000Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block00992_01024.quantiles
  · exact screenExample100000Block00992_01024.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows00768_00832 : List CellEndpoint := screenA100000Rows00768_00800++screenA100000Rows00800_00832
theorem screenA100000Block00768_00832 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00768 screenA100000Boundary00832 screenA100000Rows00768_00832 :=
  screenA100000Block00768_00800.append screenA100000Block00800_00832

def screenA100000Rows00832_00896 : List CellEndpoint := screenA100000Rows00832_00864++screenA100000Rows00864_00896
theorem screenA100000Block00832_00896 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00832 screenA100000Boundary00896 screenA100000Rows00832_00896 :=
  screenA100000Block00832_00864.append screenA100000Block00864_00896

def screenA100000Rows00768_00896 : List CellEndpoint := screenA100000Rows00768_00832++screenA100000Rows00832_00896
theorem screenA100000Block00768_00896 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00768 screenA100000Boundary00896 screenA100000Rows00768_00896 :=
  screenA100000Block00768_00832.append screenA100000Block00832_00896

def screenA100000Rows00896_00960 : List CellEndpoint := screenA100000Rows00896_00928++screenA100000Rows00928_00960
theorem screenA100000Block00896_00960 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00896 screenA100000Boundary00960 screenA100000Rows00896_00960 :=
  screenA100000Block00896_00928.append screenA100000Block00928_00960

def screenA100000Rows00960_01024 : List CellEndpoint := screenA100000Rows00960_00992++screenA100000Rows00992_01024
theorem screenA100000Block00960_01024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00960 screenA100000Boundary01024 screenA100000Rows00960_01024 :=
  screenA100000Block00960_00992.append screenA100000Block00992_01024

def screenA100000Rows00896_01024 : List CellEndpoint := screenA100000Rows00896_00960++screenA100000Rows00960_01024
theorem screenA100000Block00896_01024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00896 screenA100000Boundary01024 screenA100000Rows00896_01024 :=
  screenA100000Block00896_00960.append screenA100000Block00960_01024

def screenA100000Rows00768_01024 : List CellEndpoint := screenA100000Rows00768_00896++screenA100000Rows00896_01024
theorem screenA100000Block00768_01024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00768 screenA100000Boundary01024 screenA100000Rows00768_01024 :=
  screenA100000Block00768_00896.append screenA100000Block00896_01024

end V8.RealModel.ScreenGrid
