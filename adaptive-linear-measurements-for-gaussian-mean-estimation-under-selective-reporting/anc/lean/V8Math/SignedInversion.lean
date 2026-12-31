import V8Math.SignedRanges

open Real Set
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_adaptiveFactor_early_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1.25) : signedAdaptiveFactor y ≤ signedAdaptiveFactor x := by
  rw [signed_adaptiveFactor_early ⟨hx.trans_le hxy,hy⟩,
    signed_adaptiveFactor_early ⟨hx,hxy.trans hy⟩]
  apply sub_nonneg.mp
  rw [show (1-0.15432*x)^2+0.1248*x+0.0086-((1-0.15432*y)^2+0.1248*y+0.0086) =
      (y-x)*(0.30864-0.1248-0.15432^2*(x+y)) by ring]
  exact mul_nonneg (sub_nonneg.mpr hxy) (by linarith)

/-- Every target in the closed comparison interval has a feasible integer slot
    count and lies strictly below the corresponding fixed lower envelope. -/
theorem signed_integer_coverage {ε R : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hR : R ∈ Icc (0.86:ℝ) 0.93) :
    ∃ k : ℕ, (k:ℝ)*ε^2 ∈ Icc (0.45:ℝ) 0.95 ∧
      signedAdaptiveFactor ((k:ℝ)*ε^2) ≤ R ∧
        R < signedFixedFactor (2*((k:ℝ)+2)*ε^2) := by
  let s := ε^2
  let lo := ⌈(0.45:ℝ)/s⌉₊
  let hi := ⌊(0.95:ℝ)/s⌋₊
  have hs : 0 < s := sq_pos_of_pos he.1
  have hs' : s ≤ 0.015^2 := pow_le_pow_left₀ he.1.le he.2 2
  have hlo : 0.45 ≤ (lo:ℝ)*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hlor : (lo:ℝ)*s < 0.45+s := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (0.45:ℝ)/s)
    have h' := mul_lt_mul_of_pos_right h hs
    rwa [add_mul,div_mul_cancel₀ _ hs.ne',one_mul] at h'
  have hhi : (hi:ℝ)*s ≤ 0.95 := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hhil : 0.95-s < (hi:ℝ)*s := by
    have h := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (0.95/s))
    change 0.95 < ((hi:ℝ)+1)*s at h
    rw [add_mul,one_mul] at h
    linarith
  have hlohi : lo ≤ hi := by
    have hr : (lo:ℝ)*s ≤ (hi:ℝ)*s := by linarith
    exact_mod_cast (le_of_mul_le_mul_right hr hs)
  have hRhi : signedAdaptiveFactor ((hi:ℝ)*s) ≤ R := by
    have h := signed_adaptiveFactor_early_antitone
      (show 0 < (0.95:ℝ)-0.015^2 by norm_num) (show 0.95-0.015^2 ≤ (hi:ℝ)*s by linarith)
      (show (hi:ℝ)*s ≤ 1.25 by linarith)
    exact h.trans (by
      rw [signed_adaptiveFactor_early (by constructor <;> norm_num)]
      exact (by norm_num : (1-0.15432*(0.95-0.015^2))^2+0.1248*(0.95-0.015^2)+0.0086 ≤ (0.86:ℝ)).trans hR.1)
  let H : ℕ → Prop := fun k => lo ≤ k ∧ k ≤ hi ∧ signedAdaptiveFactor (k*s) ≤ R
  have hex : ∃ k, H k := ⟨hi,hlohi,le_rfl,hRhi⟩
  let k := Nat.find hex
  have hK : H k := Nat.find_spec hex
  have hklr : (lo:ℝ) ≤ k := by exact_mod_cast hK.1
  have hkhr : (k:ℝ) ≤ hi := by exact_mod_cast hK.2.1
  have hkL : 0.45 ≤ (k:ℝ)*s := hlo.trans (mul_le_mul_of_nonneg_right hklr hs.le)
  have hkU : (k:ℝ)*s ≤ 0.95 := (mul_le_mul_of_nonneg_right hkhr hs.le).trans hhi
  refine ⟨k,⟨hkL,hkU⟩,hK.2.2,?_⟩
  by_cases hk : k=lo
  · have hmon : 2*((k:ℝ)+2)*s ≤ 2*(0.45+3*0.015^2) := by rw [hk];linarith
    have hB := signed_fixedFactor_antitone (by positivity : 0 ≤ 2*((k:ℝ)+2)*s) hmon
    exact hR.2.trans_lt ((by norm_num [signedFixedFactor] :
      0.93 < signedFixedFactor (2*(0.45+3*0.015^2))).trans_le hB)
  · have hprev : k-1 < k := by omega
    have hlo' : lo ≤ k-1 := by omega
    have hhi' : k-1 ≤ hi := by omega
    have h1 : 0.45 ≤ ((k-1:ℕ):ℝ)*s :=
      hlo.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo') hs.le)
    have h2 : ((k-1:ℕ):ℝ)*s ≤ 0.95 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hhi') hs.le).trans hhi
    have hmin : ¬ H (k-1) := Nat.find_min hex hprev
    have hR' : R < signedAdaptiveFactor (((k-1:ℕ):ℝ)*s) :=
      lt_of_not_ge (fun hle => hmin ⟨hlo',hhi',hle⟩)
    have h := signed_first_range_budget_gap ⟨h1,h2⟩ ⟨he.1.le,he.2⟩
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at h
    have heq : 2*(((k:ℝ)-1)*s+3*ε^2) = 2*((k:ℝ)+2)*s := by dsimp [s]; ring
    rw [heq] at h
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hR'
    exact hR'.trans h

end
end V8.RealModel


