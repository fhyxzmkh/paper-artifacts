import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data06144

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows06144_06176 : List CellEndpoint := screenExample100000Rows06144_06176

theorem screenA100000Block06144_06176 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06144 screenA100000Boundary06176 screenA100000Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06144_06176.quantiles
  · exact screenExample100000Block06144_06176.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06176_06208 : List CellEndpoint := screenExample100000Rows06176_06208

theorem screenA100000Block06176_06208 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06176 screenA100000Boundary06208 screenA100000Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06176_06208.quantiles
  · exact screenExample100000Block06176_06208.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06208_06240 : List CellEndpoint := screenExample100000Rows06208_06240

theorem screenA100000Block06208_06240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06208 screenA100000Boundary06240 screenA100000Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06208_06240.quantiles
  · exact screenExample100000Block06208_06240.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06240_06272 : List CellEndpoint := screenExample100000Rows06240_06272

theorem screenA100000Block06240_06272 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06240 screenA100000Boundary06272 screenA100000Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06240_06272.quantiles
  · exact screenExample100000Block06240_06272.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06272_06304 : List CellEndpoint := screenExample100000Rows06272_06304

theorem screenA100000Block06272_06304 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06272 screenA100000Boundary06304 screenA100000Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06272_06304.quantiles
  · exact screenExample100000Block06272_06304.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06304_06336 : List CellEndpoint := screenExample100000Rows06304_06336

theorem screenA100000Block06304_06336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06304 screenA100000Boundary06336 screenA100000Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06304_06336.quantiles
  · exact screenExample100000Block06304_06336.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06336_06368 : List CellEndpoint := screenExample100000Rows06336_06368

theorem screenA100000Block06336_06368 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06336 screenA100000Boundary06368 screenA100000Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06336_06368.quantiles
  · exact screenExample100000Block06336_06368.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06368_06400 : List CellEndpoint := screenExample100000Rows06368_06400

theorem screenA100000Block06368_06400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06368 screenA100000Boundary06400 screenA100000Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06368_06400.quantiles
  · exact screenExample100000Block06368_06400.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06144_06208 : List CellEndpoint := screenA100000Rows06144_06176++screenA100000Rows06176_06208
theorem screenA100000Block06144_06208 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06144 screenA100000Boundary06208 screenA100000Rows06144_06208 :=
  screenA100000Block06144_06176.append screenA100000Block06176_06208

def screenA100000Rows06208_06272 : List CellEndpoint := screenA100000Rows06208_06240++screenA100000Rows06240_06272
theorem screenA100000Block06208_06272 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06208 screenA100000Boundary06272 screenA100000Rows06208_06272 :=
  screenA100000Block06208_06240.append screenA100000Block06240_06272

def screenA100000Rows06144_06272 : List CellEndpoint := screenA100000Rows06144_06208++screenA100000Rows06208_06272
theorem screenA100000Block06144_06272 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06144 screenA100000Boundary06272 screenA100000Rows06144_06272 :=
  screenA100000Block06144_06208.append screenA100000Block06208_06272

def screenA100000Rows06272_06336 : List CellEndpoint := screenA100000Rows06272_06304++screenA100000Rows06304_06336
theorem screenA100000Block06272_06336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06272 screenA100000Boundary06336 screenA100000Rows06272_06336 :=
  screenA100000Block06272_06304.append screenA100000Block06304_06336

def screenA100000Rows06336_06400 : List CellEndpoint := screenA100000Rows06336_06368++screenA100000Rows06368_06400
theorem screenA100000Block06336_06400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06336 screenA100000Boundary06400 screenA100000Rows06336_06400 :=
  screenA100000Block06336_06368.append screenA100000Block06368_06400

def screenA100000Rows06272_06400 : List CellEndpoint := screenA100000Rows06272_06336++screenA100000Rows06336_06400
theorem screenA100000Block06272_06400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06272 screenA100000Boundary06400 screenA100000Rows06272_06400 :=
  screenA100000Block06272_06336.append screenA100000Block06336_06400

def screenA100000Rows06144_06400 : List CellEndpoint := screenA100000Rows06144_06272++screenA100000Rows06272_06400
theorem screenA100000Block06144_06400 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06144 screenA100000Boundary06400 screenA100000Rows06144_06400 :=
  screenA100000Block06144_06272.append screenA100000Block06272_06400

end V8.RealModel.ScreenGrid
