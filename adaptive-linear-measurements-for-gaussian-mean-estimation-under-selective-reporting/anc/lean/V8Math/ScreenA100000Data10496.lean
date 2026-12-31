import V8Math.ScreenA100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenExample100000Data10496

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows10496_10528 : List CellEndpoint := screenExample100000Rows10496_10528

theorem screenA100000Block10496_10528 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10496 screenA100000Boundary10528 screenA100000Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10496_10528.quantiles
  · exact screenExample100000Block10496_10528.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10528_10560 : List CellEndpoint := screenExample100000Rows10528_10560

theorem screenA100000Block10528_10560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10528 screenA100000Boundary10560 screenA100000Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10528_10560.quantiles
  · exact screenExample100000Block10528_10560.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10560_10592 : List CellEndpoint := screenExample100000Rows10560_10592

theorem screenA100000Block10560_10592 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10560 screenA100000Boundary10592 screenA100000Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10560_10592.quantiles
  · exact screenExample100000Block10560_10592.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10592_10624 : List CellEndpoint := screenExample100000Rows10592_10624

theorem screenA100000Block10592_10624 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10592 screenA100000Boundary10624 screenA100000Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10592_10624.quantiles
  · exact screenExample100000Block10592_10624.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10624_10656 : List CellEndpoint := screenExample100000Rows10624_10656

theorem screenA100000Block10624_10656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10624 screenA100000Boundary10656 screenA100000Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10624_10656.quantiles
  · exact screenExample100000Block10624_10656.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10656_10688 : List CellEndpoint := screenExample100000Rows10656_10688

theorem screenA100000Block10656_10688 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10656 screenA100000Boundary10688 screenA100000Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10656_10688.quantiles
  · exact screenExample100000Block10656_10688.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10688_10720 : List CellEndpoint := screenExample100000Rows10688_10720

theorem screenA100000Block10688_10720 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10688 screenA100000Boundary10720 screenA100000Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10688_10720.quantiles
  · exact screenExample100000Block10688_10720.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10720_10752 : List CellEndpoint := screenExample100000Rows10720_10752

theorem screenA100000Block10720_10752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10720 screenA100000Boundary10752 screenA100000Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · exact screenExample100000Block10720_10752.quantiles
  · exact screenExample100000Block10720_10752.metadata
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA100000Rows10496_10560 : List CellEndpoint := screenA100000Rows10496_10528++screenA100000Rows10528_10560
theorem screenA100000Block10496_10560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10496 screenA100000Boundary10560 screenA100000Rows10496_10560 :=
  screenA100000Block10496_10528.append screenA100000Block10528_10560

def screenA100000Rows10560_10624 : List CellEndpoint := screenA100000Rows10560_10592++screenA100000Rows10592_10624
theorem screenA100000Block10560_10624 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10560 screenA100000Boundary10624 screenA100000Rows10560_10624 :=
  screenA100000Block10560_10592.append screenA100000Block10592_10624

def screenA100000Rows10496_10624 : List CellEndpoint := screenA100000Rows10496_10560++screenA100000Rows10560_10624
theorem screenA100000Block10496_10624 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10496 screenA100000Boundary10624 screenA100000Rows10496_10624 :=
  screenA100000Block10496_10560.append screenA100000Block10560_10624

def screenA100000Rows10624_10688 : List CellEndpoint := screenA100000Rows10624_10656++screenA100000Rows10656_10688
theorem screenA100000Block10624_10688 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10624 screenA100000Boundary10688 screenA100000Rows10624_10688 :=
  screenA100000Block10624_10656.append screenA100000Block10656_10688

def screenA100000Rows10688_10752 : List CellEndpoint := screenA100000Rows10688_10720++screenA100000Rows10720_10752
theorem screenA100000Block10688_10752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10688 screenA100000Boundary10752 screenA100000Rows10688_10752 :=
  screenA100000Block10688_10720.append screenA100000Block10720_10752

def screenA100000Rows10624_10752 : List CellEndpoint := screenA100000Rows10624_10688++screenA100000Rows10688_10752
theorem screenA100000Block10624_10752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10624 screenA100000Boundary10752 screenA100000Rows10624_10752 :=
  screenA100000Block10624_10688.append screenA100000Block10688_10752

def screenA100000Rows10496_10752 : List CellEndpoint := screenA100000Rows10496_10624++screenA100000Rows10624_10752
theorem screenA100000Block10496_10752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10496 screenA100000Boundary10752 screenA100000Rows10496_10752 :=
  screenA100000Block10496_10624.append screenA100000Block10624_10752

end V8.RealModel.ScreenGrid
