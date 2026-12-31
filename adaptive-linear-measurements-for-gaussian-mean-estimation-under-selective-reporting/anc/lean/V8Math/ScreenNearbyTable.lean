import V8Math.ScreenNearbyAnchorTables

open V8.RealModel.QuadCheck
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
namespace V8.RealModel.ScreenGrid

def normalAnchorAt (i : ℕ) : Box × Box :=
  if i < 96 then normalAnchor000[i-0]?.getD (0,0) else
  if i < 192 then normalAnchor096[i-96]?.getD (0,0) else
  if i < 288 then normalAnchor192[i-192]?.getD (0,0) else
  if i < 384 then normalAnchor288[i-288]?.getD (0,0) else
  if i < 480 then normalAnchor384[i-384]?.getD (0,0) else
  if i < 576 then normalAnchor480[i-480]?.getD (0,0) else
  if i < 672 then normalAnchor576[i-576]?.getD (0,0) else
  if i < 768 then normalAnchor672[i-672]?.getD (0,0) else
  if i < 864 then normalAnchor768[i-768]?.getD (0,0) else
  if i < 901 then normalAnchor864[i-864]?.getD (0,0) else
  (fastQAt ((i:ℤ)*10^98),pdfAt ((i:ℤ)*10^98))


theorem normalAnchorAt_checked (i : ℕ) :
    let row := normalAnchorAt i
    let q := fastQAt ((i:ℤ)*10^98)
    let p := pdfAt ((i:ℤ)*10^98)
    row.1.lo ≤ q.lo ∧ q.hi ≤ row.1.hi ∧ row.2.lo ≤ p.lo ∧ p.hi ≤ row.2.hi := by
  unfold normalAnchorAt
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · have h := normalAnchor000_checked ⟨i-0, by omega⟩
    have he : 0+(i-0)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor096_checked ⟨i-96, by omega⟩
    have he : 96+(i-96)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor192_checked ⟨i-192, by omega⟩
    have he : 192+(i-192)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor288_checked ⟨i-288, by omega⟩
    have he : 288+(i-288)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor384_checked ⟨i-384, by omega⟩
    have he : 384+(i-384)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor480_checked ⟨i-480, by omega⟩
    have he : 480+(i-480)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor576_checked ⟨i-576, by omega⟩
    have he : 576+(i-576)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor672_checked ⟨i-672, by omega⟩
    have he : 672+(i-672)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor768_checked ⟨i-768, by omega⟩
    have he : 768+(i-768)=i := by omega
    simpa only [he] using h
  · have h := normalAnchor864_checked ⟨i-864, by omega⟩
    have he : 864+(i-864)=i := by omega
    simpa only [he] using h
  · simp

def nearbyQNode (a : ℤ) : Box := (normalAnchorAt (a/10000).toNat).1
def nearbyPdfNode (a : ℤ) : Box := (normalAnchorAt (a/10000).toNat).2

private theorem anchorGrid_eq {x : ℤ} (hx : 0 ≤ x) :
    ((nearbyAnchor x/10000).toNat:ℤ)*10^98 = nearbyAnchor x*10^94 := by
  have h : 0 ≤ x/10000 := Int.ediv_nonneg hx (by decide)
  unfold nearbyAnchor
  rw [Int.mul_ediv_cancel _ (by decide : (10000:ℤ)≠0),Int.toNat_of_nonneg h]
  ring

theorem nearbyQNode_holds {x : ℤ} (hx : 0 ≤ x) :
    (nearbyQNode (nearbyAnchor x)).Holds (Q (micros (nearbyAnchor x))) := by
  have h := normalAnchorAt_checked (nearbyAnchor x/10000).toNat
  dsimp only at h
  rw [anchorGrid_eq hx] at h
  have hb := fastTailMicros_sound (nearbyAnchor x)
  have h₁ : ((nearbyQNode (nearbyAnchor x)).lo:ℝ) ≤ ((fastTailMicros (nearbyAnchor x)).lo:ℝ) := by
    exact_mod_cast h.1
  have h₂ : ((fastTailMicros (nearbyAnchor x)).hi:ℝ) ≤ ((nearbyQNode (nearbyAnchor x)).hi:ℝ) := by
    exact_mod_cast h.2.1
  exact ⟨h₁.trans hb.1,hb.2.trans h₂⟩

theorem nearbyPdfNode_holds {x : ℤ} (hx : 0 ≤ x) :
    (nearbyPdfNode (nearbyAnchor x)).Holds (phi (micros (nearbyAnchor x))) := by
  have h := normalAnchorAt_checked (nearbyAnchor x/10000).toNat
  dsimp only at h
  rw [anchorGrid_eq hx] at h
  have hb := pdfAt_holds (((nearbyAnchor x/10000).toNat:ℤ)*10^98)
  rw [anchorGrid_eq hx] at hb
  have he : (((nearbyAnchor x*10^94:ℤ):ℝ)/S) = micros (nearbyAnchor x) := by
    unfold S micros
    push_cast
    ring
  rw [he] at hb
  have h₁ : ((nearbyPdfNode (nearbyAnchor x)).lo:ℝ) ≤ ((pdfAt (nearbyAnchor x*10^94)).lo:ℝ) := by
    exact_mod_cast h.2.2.1
  have h₂ : ((pdfAt (nearbyAnchor x*10^94)).hi:ℝ) ≤ ((nearbyPdfNode (nearbyAnchor x)).hi:ℝ) := by
    exact_mod_cast h.2.2.2
  exact ⟨h₁.trans hb.1,hb.2.trans h₂⟩

def cachedTailMicros (x : ℤ) : Box :=
  if 0 ≤ x ∧ x ≤ 9000000 then nearbyTailBox nearbyQNode nearbyPdfNode x else fastTailMicros x

theorem cachedTailMicros_holds (x : ℤ) : (cachedTailMicros x).Holds (Q (micros x)) := by
  unfold cachedTailMicros
  split_ifs with hx
  · exact nearbyTailBox_holds hx.1 hx.2 (nearbyQNode_holds hx.1) (nearbyPdfNode_holds hx.1)
  · exact fastTailMicros_sound x


end V8.RealModel.ScreenGrid
