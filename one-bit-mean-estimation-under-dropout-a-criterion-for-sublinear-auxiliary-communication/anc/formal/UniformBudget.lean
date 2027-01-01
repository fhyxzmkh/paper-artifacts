import LocalCertificate
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 2400000

theorem choose_slack {v R : ℝ} (hv : 0 < v) (hr : 0 ≤ R) :
    ∃ A θ : ℝ, 1 ≤ A ∧ 0 < θ ∧ θ < 1 ∧
      3600 ≤ A^2*v ∧ 9216*R*θ ≤ v := by
  let A := 1+3600/v
  let θ := v/(v+9216*R+1)
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have h1 : 3600 ≤ A*v := by unfold A; field_simp; linarith
  have ht : 0 < v+9216*R+1 := by positivity
  refine ⟨A,θ,ha,by unfold θ; positivity,?_,?_,?_⟩
  · unfold θ
    rw [div_lt_iff₀ ht]
    linarith
  · exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) hv.le)
  · unfold θ
    rw [← mul_div_assoc,div_le_iff₀ ht]
    nlinarith

theorem choose_base {v R : ℝ} (hv : 0 < v) (A L : ℝ) (M : ℕ) (hm : 0 < M) :
    ∃ a : ℕ, M ∣ a ∧ 8 ≤ (a:ℝ) ∧ L ≤ a ∧ A^2 ≤ a ∧ 2304*R ≤ (a:ℝ)*v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max 8 L) (max (A^2) (2304*R/v)))
  have hmn : n ≤ M*n := Nat.le_mul_of_pos_left n hm
  have h := hn.le.trans (show (n:ℝ) ≤ (M*n:ℕ) by exact_mod_cast hmn)
  rw [max_le_iff,max_le_iff,max_le_iff,div_le_iff₀ hv] at h
  exact ⟨M*n,dvd_mul_right _ _,h.1.1,h.1.2,h.2⟩

theorem choose_widths {v R : ℝ} (hv : 0 < v) (hr : 0 ≤ R) (a H W : ℝ) :
    ∃ J : ℕ, 0 < J ∧ a ≤ J*v ∧ 4608*R*H ≤ J*v ∧
      ∀ P : ℝ, P ≤ W/J → 12*P ≤ v ∧ 576*R*P ≤ v^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt
    (max 0 (max (max (a/v) (4608*R*H/v)) (max (12*W/v) (576*R*W/v^2))))
  simp only [max_lt_iff,div_lt_iff₀ hv,div_lt_iff₀ (sq_pos_of_pos hv)] at hJ
  have hj := hJ.1
  refine ⟨J,by exact_mod_cast hj,hJ.2.1.1.le,hJ.2.1.2.le,?_⟩
  intro P hp
  rw [le_div_iff₀ hj] at hp
  constructor
  · apply le_of_mul_le_mul_right _ hj
    linarith [hJ.2.2.1]
  · apply le_of_mul_le_mul_right _ hj
    linarith [hJ.2.2.2,mul_le_mul_of_nonneg_left hp hr]

/-- v is supplied by dropout geometry before any list is chosen.
    M,L,H can be fixed after theta. K,Y are fixed only after J.
    F is independent of the realized sparse mass. -/
theorem uniform_budget {v R : ℝ} (hv : 0 < v) (hr : 0 ≤ R) (D : ℝ) :
    ∃ A θ : ℝ, 1 ≤ A ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (M : ℕ), 0 < M → ∀ (L H : ℝ), 0 ≤ H →
      ∃ a : ℕ, M ∣ a ∧ 8 ≤ (a:ℝ) ∧ L ≤ a ∧ A^2 ≤ a ∧
      ∃ J : ℕ, 0 < J ∧ ∀ K Y : ℝ, 0 ≤ Y →
      ∃ F : ℕ, 0 < F ∧ ∀ P : ℝ, P ≤ 128*A^2*D/J →
        V3Budget v R Y a A θ H P K (K^2) K J F := by
  obtain ⟨A,θ,hA,ht,ht',hs,hD⟩ := choose_slack hv hr
  refine ⟨A,θ,hA,ht,ht',?_⟩
  intro M hm L H hh
  obtain ⟨a,hd,h8,hl,ha,he⟩ := choose_base (R:=R) hv A L M hm
  obtain ⟨J,hj,hsize,htree,hp⟩ := choose_widths hv hr a H (128*A^2*D)
  refine ⟨a,hd,h8,hl,ha,J,hj,?_⟩
  intro K Y hy
  obtain ⟨F,hF⟩ := exists_nat_gt (max 0 (768*Y*stepConstant K (K^2) K*K/v^2))
  rw [max_lt_iff,div_lt_iff₀ (sq_pos_of_pos hv)] at hF
  refine ⟨F,by exact_mod_cast hF.1,?_⟩
  intro P hP
  exact ⟨hv,hr,hy,by linarith,by linarith,hh,hj,hs,he,hD,(hp P hP).1,
    (hp P hP).2,hsize,htree,hF.2.le⟩

theorem late_bias (B : ℝ) {v : ℝ} (hv : 0 < v) (ε : ℕ → ℝ)
    (h : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, B*ε n ≤ v/16 := by
  have ht : Filter.Tendsto (fun n => B*ε n) Filter.atTop (nhds 0) := by
    simpa using h.const_mul B
  exact ht.eventually (ge_mem_nhds (by positivity))

end Dropout

#print axioms Dropout.choose_slack
#print axioms Dropout.choose_base
#print axioms Dropout.choose_widths
#print axioms Dropout.uniform_budget
#print axioms Dropout.late_bias
