import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data04608

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows04608_04640 : List CellEndpoint := screenExample100000Rows04608_04640

theorem screenA100000Block04608_04640 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04608 screenA100000Boundary04640 screenA100000Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04608_04640.quantiles
  · exact screenExample100000Block04608_04640.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04640_04672 : List CellEndpoint := screenExample100000Rows04640_04672

theorem screenA100000Block04640_04672 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04640 screenA100000Boundary04672 screenA100000Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04640_04672.quantiles
  · exact screenExample100000Block04640_04672.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04672_04704 : List CellEndpoint := screenExample100000Rows04672_04704

theorem screenA100000Block04672_04704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04672 screenA100000Boundary04704 screenA100000Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04672_04704.quantiles
  · exact screenExample100000Block04672_04704.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04704_04736 : List CellEndpoint := screenExample100000Rows04704_04736

theorem screenA100000Block04704_04736 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04704 screenA100000Boundary04736 screenA100000Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04704_04736.quantiles
  · exact screenExample100000Block04704_04736.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04736_04768 : List CellEndpoint := screenExample100000Rows04736_04768

theorem screenA100000Block04736_04768 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04736 screenA100000Boundary04768 screenA100000Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04736_04768.quantiles
  · exact screenExample100000Block04736_04768.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04768_04800 : List CellEndpoint := screenExample100000Rows04768_04800

theorem screenA100000Block04768_04800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04768 screenA100000Boundary04800 screenA100000Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04768_04800.quantiles
  · exact screenExample100000Block04768_04800.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04800_04832 : List CellEndpoint := screenExample100000Rows04800_04832

theorem screenA100000Block04800_04832 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04800 screenA100000Boundary04832 screenA100000Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04800_04832.quantiles
  · exact screenExample100000Block04800_04832.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04832_04864 : List CellEndpoint := screenExample100000Rows04832_04864

theorem screenA100000Block04832_04864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04832 screenA100000Boundary04864 screenA100000Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block04832_04864.quantiles
  · exact screenExample100000Block04832_04864.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows04608_04672 : List CellEndpoint := screenA100000Rows04608_04640++screenA100000Rows04640_04672
theorem screenA100000Block04608_04672 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04608 screenA100000Boundary04672 screenA100000Rows04608_04672 :=
  screenA100000Block04608_04640.append screenA100000Block04640_04672

def screenA100000Rows04672_04736 : List CellEndpoint := screenA100000Rows04672_04704++screenA100000Rows04704_04736
theorem screenA100000Block04672_04736 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04672 screenA100000Boundary04736 screenA100000Rows04672_04736 :=
  screenA100000Block04672_04704.append screenA100000Block04704_04736

def screenA100000Rows04608_04736 : List CellEndpoint := screenA100000Rows04608_04672++screenA100000Rows04672_04736
theorem screenA100000Block04608_04736 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04608 screenA100000Boundary04736 screenA100000Rows04608_04736 :=
  screenA100000Block04608_04672.append screenA100000Block04672_04736

def screenA100000Rows04736_04800 : List CellEndpoint := screenA100000Rows04736_04768++screenA100000Rows04768_04800
theorem screenA100000Block04736_04800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04736 screenA100000Boundary04800 screenA100000Rows04736_04800 :=
  screenA100000Block04736_04768.append screenA100000Block04768_04800

def screenA100000Rows04800_04864 : List CellEndpoint := screenA100000Rows04800_04832++screenA100000Rows04832_04864
theorem screenA100000Block04800_04864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04800 screenA100000Boundary04864 screenA100000Rows04800_04864 :=
  screenA100000Block04800_04832.append screenA100000Block04832_04864

def screenA100000Rows04736_04864 : List CellEndpoint := screenA100000Rows04736_04800++screenA100000Rows04800_04864
theorem screenA100000Block04736_04864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04736 screenA100000Boundary04864 screenA100000Rows04736_04864 :=
  screenA100000Block04736_04800.append screenA100000Block04800_04864

def screenA100000Rows04608_04864 : List CellEndpoint := screenA100000Rows04608_04736++screenA100000Rows04736_04864
theorem screenA100000Block04608_04864 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04608 screenA100000Boundary04864 screenA100000Rows04608_04864 :=
  screenA100000Block04608_04736.append screenA100000Block04736_04864

end V8.RealModel.ScreenGrid
