import Paper.LayerPowerMoments
import Paper.Table2BinomialTail
import Paper.MaskFeedbackEnergy
import Paper.ScalarRisk

set_option autoImplicit false

namespace Paper

variable {T m h : ℕ}

theorem layerMask_density_gap_energy (f : Fin (T+1) → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hf₁ : ∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i = (2 : ℝ)^T)
    (μ : ℝ) (hμ : ∀ _ : Fin T, 0 ≤ μ ∧ μ ≤ 1) :
    uniformMean (fun u => ((layerMask f hf hf₁).density u - (productMask (fun _ => μ) hμ).density u)^2) =
      (∑ i : Fin (T+1), (T.choose i.val : ℝ) * (f i - productLayerDensity T μ i)^2) / (2 : ℝ)^T := by
  simp_rw [layerMask_density, productMask_density_layer, uniformMean, cube_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [sum_by_layers (fun i => (f i - productLayerDensity T μ i)^2)]

/-- Exact layer certificates for the frozen moment-matching mechanism in Table 2. -/
theorem table2_layerMask_verified_with_tolerance (hT : 0 < T) (hh : 1 ≤ h) (f : Fin (T+1) → ℝ)
    {ε β a b μ E V δ : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hμ : 0 < μ) (hμ₀ : μ ≤ 1 - β)
    (hbox : ∀ i, a ≤ f i ∧ f i ≤ b) (ha : β ≤ a) (hRatio : b ≤ Real.exp ε * a)
    (hPower : ∀ j : ℕ, j ≤ h →
      (∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i * (i.val : ℝ)^j) =
      ∑ i : Fin (T+1), (T.choose i.val : ℝ) * productLayerDensity T μ i * (i.val : ℝ)^j)
    (hE : (∑ i : Fin (T+1), (T.choose i.val : ℝ) * (f i - productLayerDensity T μ i)^2) /
      (2 : ℝ)^T ≤ E)
    (bits : ℕ) (hBits : (bits : ℝ) * (25 / 36) ≤ (9 / 800) * m * β)
    (hδ₀ : 0 ≤ δ)
    (hδ : (((m+1 : ℕ) : ℝ)^2) * E *
      (((2 : ℝ)^bits)⁻¹ + ((1 + 17 / 20 * m * β)⁻¹)^(h+1)) ≤ δ^2)
    (hR : (1 - μ^2) / (4 * ((m+1 : ℕ) : ℝ) * μ^2) ≤ V) :
    ∃ q : MaskLaw T,
      (∀ u, q.density u = f (layerIndex u)) ∧
      (∀ I : Finset (Fin T), I.card ≤ h → q.moment I = μ^I.card) ∧
      PureLDP q.channel ε ∧ Calibrated q.channel (fun _ => μ) ∧
      Dfb q (m+1) ≤ δ ∧
      jointRisk (m+1) q.channel ≤ V ∧ coordinateRisk (m+1) q.channel ≤ V := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hf (i : Fin (T+1)) : 0 ≤ f i := hβ.le.trans (ha.trans (hbox i).1)
  have hf₁ : ∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i = (2 : ℝ)^T := by
    have he := hPower 0 (Nat.zero_le h)
    simp only [pow_zero, mul_one] at he
    exact he.trans (productLayerDensity_normalized T μ)
  let q := layerMask f hf hf₁
  have hμ₁ : μ ≤ 1 := hμ₀.trans (by linarith)
  let g (t : Fin T) : ℝ := μ
  let hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun _ => ⟨hμ.le, hμ₁⟩
  have hMom := layerMask_moment_eq_of_power_moments f μ ⟨hμ.le, hμ₁⟩ hf hf₁ hPower
  have hCal : Calibrated q.channel g := (q.channel_calibrated_iff g).2 fun t => by
    refine ⟨hμ, ?_⟩
    simpa only [MaskLaw.moment_singleton, Finset.card_singleton, pow_one] using
      hMom {t} (by simpa only [Finset.card_singleton] using hh)
  have hPriv : PureLDP q.channel ε :=
    layerMask_pureLDP_of_bounds f hf hf₁ a b ε (fun i => (hbox i).1) (fun i => (hbox i).2) hRatio
  have hC : uniformMean (fun u => (q.density u - (productMask g hg).density u)^2) ≤ E :=
    (layerMask_density_gap_energy f hf hf₁ μ hg).trans_le hE
  have hTV := productMask_feedback_squared_of_energy (m := m) hβ hβ' q g hg (fun _ => hμ₀)
    (fun u => by rw [layerMask_density]; exact ha.trans (hbox _).1)
    (fun I hI => by rw [hMom I hI, Finset.prod_const]) E hC _
    (ScalarRisk.binomialNegativeMoment_85 m (h+1) bits ⟨hβ.le, hβ'.le⟩ hBits)
  have hδ' := (sq_le_sq₀ (Dfb_nonneg q _) hδ₀).1 (hTV.trans hδ)
  have hInv := (ScalarRisk.Rn_le_inversion (Nat.succ_pos m) ⟨hμ.le, hμ₁⟩ hμ.ne').trans hR
  have hJ := ScalarRisk.jointRisk_mask_eq_max (n := m+1) hT hCal
  have hCoord := ScalarRisk.coordinateRisk_calibrated_eq_max (n := m+1) hT hCal
  simp only [g, ciSup_const] at hJ hCoord
  exact ⟨q, layerMask_density f hf hf₁, hMom, hPriv, hCal, hδ', hJ.le.trans hInv,
    hCoord.le.trans hInv⟩

theorem table2_layerMask_verified (hT : 0 < T) (hh : 1 ≤ h) (f : Fin (T+1) → ℝ)
    {ε β a b μ E V : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hμ : 0 < μ) (hμ₀ : μ ≤ 1 - β)
    (hbox : ∀ i, a ≤ f i ∧ f i ≤ b) (ha : β ≤ a) (hRatio : b ≤ Real.exp ε * a)
    (hPower : ∀ j : ℕ, j ≤ h →
      (∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i * (i.val : ℝ)^j) =
      ∑ i : Fin (T+1), (T.choose i.val : ℝ) * productLayerDensity T μ i * (i.val : ℝ)^j)
    (hE : (∑ i : Fin (T+1), (T.choose i.val : ℝ) * (f i - productLayerDensity T μ i)^2) /
      (2 : ℝ)^T ≤ E)
    (bits : ℕ) (hBits : (bits : ℝ) * (25 / 36) ≤ (9 / 800) * m * β)
    (hδ : (((m+1 : ℕ) : ℝ)^2) * E *
      (((2 : ℝ)^bits)⁻¹ + ((1 + 17 / 20 * m * β)⁻¹)^(h+1)) ≤ (((2 : ℝ)^40)⁻¹)^2)
    (hR : (1 - μ^2) / (4 * ((m+1 : ℕ) : ℝ) * μ^2) ≤ V) :
    ∃ q : MaskLaw T,
      (∀ u, q.density u = f (layerIndex u)) ∧
      (∀ I : Finset (Fin T), I.card ≤ h → q.moment I = μ^I.card) ∧
      PureLDP q.channel ε ∧ Calibrated q.channel (fun _ => μ) ∧
      Dfb q (m+1) ≤ ((2 : ℝ)^40)⁻¹ ∧
      jointRisk (m+1) q.channel ≤ V ∧ coordinateRisk (m+1) q.channel ≤ V := by
  exact table2_layerMask_verified_with_tolerance hT hh f hβ hβ' hμ hμ₀ hbox ha hRatio hPower
    hE bits hBits (by positivity) hδ hR

end Paper
