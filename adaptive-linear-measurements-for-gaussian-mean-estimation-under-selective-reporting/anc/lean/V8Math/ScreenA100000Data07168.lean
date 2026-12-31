import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data07168

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows07168_07200 : List CellEndpoint := screenExample100000Rows07168_07200

theorem screenA100000Block07168_07200 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07168 screenA100000Boundary07200 screenA100000Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07168_07200.quantiles
  · exact screenExample100000Block07168_07200.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07200_07232 : List CellEndpoint := screenExample100000Rows07200_07232

theorem screenA100000Block07200_07232 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07200 screenA100000Boundary07232 screenA100000Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07200_07232.quantiles
  · exact screenExample100000Block07200_07232.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07232_07264 : List CellEndpoint := screenExample100000Rows07232_07264

theorem screenA100000Block07232_07264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07232 screenA100000Boundary07264 screenA100000Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07232_07264.quantiles
  · exact screenExample100000Block07232_07264.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07264_07296 : List CellEndpoint := screenExample100000Rows07264_07296

theorem screenA100000Block07264_07296 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07264 screenA100000Boundary07296 screenA100000Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07264_07296.quantiles
  · exact screenExample100000Block07264_07296.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07296_07328 : List CellEndpoint := screenExample100000Rows07296_07328

theorem screenA100000Block07296_07328 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07296 screenA100000Boundary07328 screenA100000Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07296_07328.quantiles
  · exact screenExample100000Block07296_07328.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07328_07360 : List CellEndpoint := screenExample100000Rows07328_07360

theorem screenA100000Block07328_07360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07328 screenA100000Boundary07360 screenA100000Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07328_07360.quantiles
  · exact screenExample100000Block07328_07360.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07360_07392 : List CellEndpoint := screenExample100000Rows07360_07392

theorem screenA100000Block07360_07392 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07360 screenA100000Boundary07392 screenA100000Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07360_07392.quantiles
  · exact screenExample100000Block07360_07392.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07392_07424 : List CellEndpoint := screenExample100000Rows07392_07424

theorem screenA100000Block07392_07424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07392 screenA100000Boundary07424 screenA100000Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block07392_07424.quantiles
  · exact screenExample100000Block07392_07424.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows07168_07232 : List CellEndpoint := screenA100000Rows07168_07200++screenA100000Rows07200_07232
theorem screenA100000Block07168_07232 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07168 screenA100000Boundary07232 screenA100000Rows07168_07232 :=
  screenA100000Block07168_07200.append screenA100000Block07200_07232

def screenA100000Rows07232_07296 : List CellEndpoint := screenA100000Rows07232_07264++screenA100000Rows07264_07296
theorem screenA100000Block07232_07296 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07232 screenA100000Boundary07296 screenA100000Rows07232_07296 :=
  screenA100000Block07232_07264.append screenA100000Block07264_07296

def screenA100000Rows07168_07296 : List CellEndpoint := screenA100000Rows07168_07232++screenA100000Rows07232_07296
theorem screenA100000Block07168_07296 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07168 screenA100000Boundary07296 screenA100000Rows07168_07296 :=
  screenA100000Block07168_07232.append screenA100000Block07232_07296

def screenA100000Rows07296_07360 : List CellEndpoint := screenA100000Rows07296_07328++screenA100000Rows07328_07360
theorem screenA100000Block07296_07360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07296 screenA100000Boundary07360 screenA100000Rows07296_07360 :=
  screenA100000Block07296_07328.append screenA100000Block07328_07360

def screenA100000Rows07360_07424 : List CellEndpoint := screenA100000Rows07360_07392++screenA100000Rows07392_07424
theorem screenA100000Block07360_07424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07360 screenA100000Boundary07424 screenA100000Rows07360_07424 :=
  screenA100000Block07360_07392.append screenA100000Block07392_07424

def screenA100000Rows07296_07424 : List CellEndpoint := screenA100000Rows07296_07360++screenA100000Rows07360_07424
theorem screenA100000Block07296_07424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07296 screenA100000Boundary07424 screenA100000Rows07296_07424 :=
  screenA100000Block07296_07360.append screenA100000Block07360_07424

def screenA100000Rows07168_07424 : List CellEndpoint := screenA100000Rows07168_07296++screenA100000Rows07296_07424
theorem screenA100000Block07168_07424 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07168 screenA100000Boundary07424 screenA100000Rows07168_07424 :=
  screenA100000Block07168_07296.append screenA100000Block07296_07424

end V8.RealModel.ScreenGrid
