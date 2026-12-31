import V8Math.GainDrift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {B q p M t a : ℝ} {f : ℝ → ℝ}

variable {c : ℝ}

/-- The sum reaches one whenever either threshold is crossed. We freeze
    at one even if the two terms together reach it earlier. -/
def rawCharge (B q M t : ℝ) := B^2/q*t + (32*B)^2/q^2*M^2

def nextCharge (B q c M t : ℝ) := if c = 1 then 1 else min 1 (rawCharge B q M t)

def Ready (B p q c M t : ℝ) :=
  c ∈ Icc (0:ℝ) 1 ∧ (c < 1 → Survives B p M t ∧ rawCharge B q M t ≤ c)

theorem initial_ready (hB : 2 ≤ B) (q : ℝ) : Ready B 0 q 0 0 0 := by
  refine ⟨⟨le_rfl,zero_le_one⟩,fun _ => ⟨⟨hB,by norm_num,by norm_num,
    by simp,le_rfl,by norm_num⟩,?_⟩⟩
  simp [rawCharge]

theorem nextCharge_meas {X : Type} [MeasurableSpace X] {C F G : X → ℝ} (B q : ℝ)
    (hc : Measurable C) (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun x => nextCharge B q (C x) (F x) (G x)) := by
  unfold nextCharge
  apply Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const
  unfold rawCharge;fun_prop

theorem nextCharge_range (B c M : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    nextCharge B q c M t ∈ Icc (0:ℝ) 1 := by
  unfold nextCharge rawCharge
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem rawCharge_anti (B M : ℝ) (ht : 0 ≤ t) (hp : 0 < p) (hpq : p ≤ q) :
    rawCharge B q M t ≤ rawCharge B p M t := by
  unfold rawCharge
  gcongr

theorem nextCharge_alive (hB : 2 ≤ B) (hp : 0 < p)
    (h₁ : p ≤ 32*B) (h₂ : p/B^2 ≤ 1/2) (ht : 0 ≤ t)
    (hc : nextCharge B p c M t < 1) :
    Survives B p M t ∧ rawCharge B p M t = nextCharge B p c M t := by
  have hb : 0 < B := by linarith
  unfold nextCharge at hc ⊢
  split at hc
  · exact (lt_irrefl _ hc).elim
  · rename_i he
    have hh : rawCharge B p M t < 1 := (min_lt_iff.mp hc).resolve_left (lt_irrefl _)
    rw [ite_eq_right he,min_eq_right hh.le]
    have hs : (32*B)^2/p^2*M^2 ≤ 1 :=
      (le_add_of_nonneg_left (show 0 ≤ B^2/p*t by positivity)).trans hh.le
    have hv : B^2/p*t ≤ 1 :=
      (le_add_of_nonneg_right (show 0 ≤ (32*B)^2/p^2*M^2 by positivity)).trans hh.le
    have hm : |M| ≤ p/(32*B) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      field_simp at hs ⊢
      nlinarith
    have hu : t ≤ p/B^2 := by
      field_simp at hv ⊢
      linarith
    exact ⟨⟨hB,hp.le,hm.trans ((div_le_one (by positivity)).mpr h₁),hm,ht,hu.trans h₂⟩,rfl⟩

theorem nextCharge_ready (hB : 2 ≤ B) (hp : 0 < p) (hpq : p ≤ q)
    (h₁ : p ≤ 32*B) (h₂ : p/B^2 ≤ 1/2) (ht : 0 ≤ t) (c M : ℝ) :
    Ready B p q (nextCharge B p c M t) M t := by
  refine ⟨nextCharge_range B c M hp.le ht,fun hc => ?_⟩
  obtain ⟨h,he⟩ := nextCharge_alive hB hp h₁ h₂ ht hc
  exact ⟨h,(rawCharge_anti B M ht hp hpq).trans_eq he⟩

theorem variance_mark (hb : 0 < B) (hq : 0 < q) (ht : q/B^2 < t) (c M : ℝ) :
    nextCharge B q c M t = 1 := by
  unfold nextCharge
  split
  · rfl
  · apply min_eq_left
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    field_simp at ht ⊢
    linarith

theorem mean_mark (hb : 0 < B) (hq : 0 < q) (ht : 0 ≤ t)
    (hm : q/(32*B) < |M|) (c : ℝ) : nextCharge B q c M t = 1 := by
  unfold nextCharge
  split
  · rfl
  · apply min_eq_left
    unfold rawCharge
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hh := pow_le_pow_left₀ (by positivity) hm.le 2
    rw [sq_abs] at hh
    field_simp at hh ⊢
    nlinarith

end
end V8.RealModel
