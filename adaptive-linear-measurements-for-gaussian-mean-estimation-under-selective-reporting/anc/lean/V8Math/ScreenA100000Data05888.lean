import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data05888

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows05888_05920 : List CellEndpoint := screenExample100000Rows05888_05920

theorem screenA100000Block05888_05920 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05888 screenA100000Boundary05920 screenA100000Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05888_05920.quantiles
  · exact screenExample100000Block05888_05920.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05920_05952 : List CellEndpoint := screenExample100000Rows05920_05952

theorem screenA100000Block05920_05952 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05920 screenA100000Boundary05952 screenA100000Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05920_05952.quantiles
  · exact screenExample100000Block05920_05952.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05952_05984 : List CellEndpoint := screenExample100000Rows05952_05984

theorem screenA100000Block05952_05984 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05952 screenA100000Boundary05984 screenA100000Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05952_05984.quantiles
  · exact screenExample100000Block05952_05984.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05984_06016 : List CellEndpoint := screenExample100000Rows05984_06016

theorem screenA100000Block05984_06016 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05984 screenA100000Boundary06016 screenA100000Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block05984_06016.quantiles
  · exact screenExample100000Block05984_06016.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06016_06048 : List CellEndpoint := screenExample100000Rows06016_06048

theorem screenA100000Block06016_06048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06016 screenA100000Boundary06048 screenA100000Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06016_06048.quantiles
  · exact screenExample100000Block06016_06048.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06048_06080 : List CellEndpoint := screenExample100000Rows06048_06080

theorem screenA100000Block06048_06080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06048 screenA100000Boundary06080 screenA100000Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06048_06080.quantiles
  · exact screenExample100000Block06048_06080.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06080_06112 : List CellEndpoint := screenExample100000Rows06080_06112

theorem screenA100000Block06080_06112 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06080 screenA100000Boundary06112 screenA100000Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06080_06112.quantiles
  · exact screenExample100000Block06080_06112.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows06112_06144 : List CellEndpoint := screenExample100000Rows06112_06144

theorem screenA100000Block06112_06144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06112 screenA100000Boundary06144 screenA100000Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block06112_06144.quantiles
  · exact screenExample100000Block06112_06144.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows05888_05952 : List CellEndpoint := screenA100000Rows05888_05920++screenA100000Rows05920_05952
theorem screenA100000Block05888_05952 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05888 screenA100000Boundary05952 screenA100000Rows05888_05952 :=
  screenA100000Block05888_05920.append screenA100000Block05920_05952

def screenA100000Rows05952_06016 : List CellEndpoint := screenA100000Rows05952_05984++screenA100000Rows05984_06016
theorem screenA100000Block05952_06016 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05952 screenA100000Boundary06016 screenA100000Rows05952_06016 :=
  screenA100000Block05952_05984.append screenA100000Block05984_06016

def screenA100000Rows05888_06016 : List CellEndpoint := screenA100000Rows05888_05952++screenA100000Rows05952_06016
theorem screenA100000Block05888_06016 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05888 screenA100000Boundary06016 screenA100000Rows05888_06016 :=
  screenA100000Block05888_05952.append screenA100000Block05952_06016

def screenA100000Rows06016_06080 : List CellEndpoint := screenA100000Rows06016_06048++screenA100000Rows06048_06080
theorem screenA100000Block06016_06080 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06016 screenA100000Boundary06080 screenA100000Rows06016_06080 :=
  screenA100000Block06016_06048.append screenA100000Block06048_06080

def screenA100000Rows06080_06144 : List CellEndpoint := screenA100000Rows06080_06112++screenA100000Rows06112_06144
theorem screenA100000Block06080_06144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06080 screenA100000Boundary06144 screenA100000Rows06080_06144 :=
  screenA100000Block06080_06112.append screenA100000Block06112_06144

def screenA100000Rows06016_06144 : List CellEndpoint := screenA100000Rows06016_06080++screenA100000Rows06080_06144
theorem screenA100000Block06016_06144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06016 screenA100000Boundary06144 screenA100000Rows06016_06144 :=
  screenA100000Block06016_06080.append screenA100000Block06080_06144

def screenA100000Rows05888_06144 : List CellEndpoint := screenA100000Rows05888_06016++screenA100000Rows06016_06144
theorem screenA100000Block05888_06144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05888 screenA100000Boundary06144 screenA100000Rows05888_06144 :=
  screenA100000Block05888_06016.append screenA100000Block06016_06144

end V8.RealModel.ScreenGrid
