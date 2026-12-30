import IntegerTable
import Paper.Table2PureLower
import Paper.Table2ApproxSeparation
import Paper.ClippedProductComparisons
import Paper.IntegerThresholdRows256
import Paper.IntegerThresholdRows512
import Paper.IntegerThresholdRows1024

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Preprint.Comparison
open Paper

/-- Pure floors use units of 10^-5. All other entries use 10^-6. -/
def RowClaim (e T n p a z c b r : ℕ) : Prop :=
  (∀ (Q : Channel T) (μ : Fin T → ℝ), Calibrated Q μ → PureLDP Q e →
      D Q n = 0 → (p:ℝ)/10^5 ≤ jointRisk n Q) ∧
  (∀ (Q : Channel T) (μ : Fin T → ℝ), Calibrated Q μ → ApproxLDP Q e (1/10^10) →
      D Q n = 0 → (a:ℝ)/10^6 ≤ jointRisk n Q) ∧
  Lattice.Upper e T n z ∧
  (∃ (num den A B : ℕ) (hd : 0 < den) (hA : 0 < A),
      Table2ClippedCertificate n T e num den A B hd hA ((c:ℝ)/10^6)) ∧
  (∃ (q : MaskLaw T) (g : ℝ), PureLDP q.channel e ∧ Calibrated q.channel (fun _ => g) ∧
      Dfb q n ≤ ((2:ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain n g)) ≤
        (b:ℝ)/10^6) ∧
  (∃ k, Table2ThresholdCertificate n T e k ((r:ℝ)/10^6)) ∧
  61*b ≤ 10*c ∧ 10*c ≤ 105*b ∧ 5*b ≤ 2*a

theorem row1 : RowClaim 4 256 65536 1750 6562 21078 15779 2563 423 := by
  unfold RowClaim
  push_cast
  obtain ⟨q,_,_,hp,hc,hd,hl⟩ := table2DirectInversion_256_4_65536
  obtain ⟨ha,hclip⟩ := table2ClippedProduct_256_4_65536
  exact ⟨fun _ _ => pureJointLower_256_4_65536,
    fun _ _ => approxJointLower_256_4_65536, Lattice.row1,
    ⟨_,12800,_,_,by decide,ha,hclip⟩, ⟨q,_,hp,hc,hd,hl⟩, ⟨_,table2IntegerThreshold_256_4_65536⟩,
    by decide,by decide,by decide⟩

theorem row2 : RowClaim 4 512 262144 1776 3901 20956 8370 1269 212 := by
  unfold RowClaim
  push_cast
  obtain ⟨q,_,_,hp,hc,hd,hl⟩ := table2DirectInversion_512_4_262144
  obtain ⟨ha,hclip⟩ := table2ClippedProduct_512_4_262144
  exact ⟨fun _ _ => pureJointLower_512_4_262144,
    fun _ _ => approxJointRiskLower_512_4_262144, Lattice.row2,
    ⟨_,102400,_,_,by decide,ha,hclip⟩, ⟨q,_,hp,hc,hd,hl⟩, ⟨_,table2IntegerThreshold_512_4_262144⟩,
    by decide,by decide,by decide⟩

theorem row3 : RowClaim 4 1024 1048576 1789 2154 20895 4392 436 107 := by
  unfold RowClaim
  push_cast
  obtain ⟨q,_,_,hp,hc,hd,hl⟩ := table2DirectInversion_1024_4_1048576
  obtain ⟨ha,hclip⟩ := table2ClippedProduct_1024_4_1048576
  exact ⟨fun _ _ => pureJointLower_1024_4_1048576,
    fun _ _ => approxJointRiskLower_1024_4_1048576, Lattice.row3,
    ⟨_,204800,_,_,by decide,ha,hclip⟩, ⟨q,_,hp,hc,hd,hl⟩, ⟨_,table2IntegerThreshold_1024_4_1048576⟩,
    by decide,by decide,by decide⟩

theorem row4 : RowClaim 1 256 1048576 1789 6135 21079 16437 1616 387 := by
  unfold RowClaim
  push_cast
  obtain ⟨q,_,_,hp,hc,hd,hl⟩ := table2DirectInversion_256_1_1048576
  obtain ⟨ha,hclip⟩ := table2ClippedProduct_256_1_1048576
  exact ⟨fun _ _ => pureJointLower_256_1_1048576,
    fun _ _ => approxJointLower_256_1_1048576, Lattice.row4,
    ⟨_,10240,_,_,by decide,ha,hclip⟩, ⟨q,_,hp,hc,hd,hl⟩, ⟨_,table2IntegerThreshold_256_1_1048576⟩,
    by decide,by decide,by decide⟩

theorem row5 : RowClaim 2 256 1048576 956 1965 5270 4152 398 99 := by
  unfold RowClaim
  push_cast
  obtain ⟨q,_,_,hp,hc,hd,hl⟩ := table2DirectInversion_256_2_1048576
  obtain ⟨ha,hclip⟩ := table2ClippedProduct_256_2_1048576
  exact ⟨fun _ _ => pureJointLower_256_2_1048576,
    fun _ _ => approxJointLower_256_2_1048576, Lattice.row5,
    ⟨_,12800,_,_,by decide,ha,hclip⟩, ⟨q,_,hp,hc,hd,hl⟩, ⟨_,table2IntegerThreshold_256_2_1048576⟩,
    by decide,by decide,by decide⟩

theorem row6 : RowClaim 4 256 1048576 332 553 1318 1065 108 27 := by
  unfold RowClaim
  push_cast
  obtain ⟨q,_,_,hp,hc,hd,hl⟩ := table2DirectInversion_256_4_1048576
  obtain ⟨ha,hclip⟩ := table2ClippedProduct_256_4_1048576
  exact ⟨fun _ _ => pureJointLower_256_4_1048576,
    fun _ _ => approxJointLower_256_4_1048576, Lattice.row6,
    ⟨_,25600,_,_,by decide,ha,hclip⟩, ⟨q,_,hp,hc,hd,hl⟩, ⟨_,table2IntegerThreshold_256_4_1048576⟩,
    by decide,by decide,by decide⟩

end Preprint.Comparison
