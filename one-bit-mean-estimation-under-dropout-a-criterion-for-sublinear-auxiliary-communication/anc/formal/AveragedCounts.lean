import WindowAtoms
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1600000

def gammaAt (δ : ℝ) (m r : ℕ) := windowAvg δ (fun p => bern p m (hit r))
def endAt (δ : ℝ) (m r : ℕ) := (bern δ m (hit r)+bern (1-δ) m (hit r))/2
def tiltedAt (δ t : ℝ) (xs : List ℝ) (r : ℕ) :=
  windowAvg δ (fun p => tilted p t xs (hit r))
def forwardAt (δ t : ℝ) (xs : List ℝ) (r : ℕ) :=
  windowAvg δ (fun p => forwardTest p t xs (hit r))

theorem window_table (δ : ℝ) (m : ℕ) (g : ℕ → ℝ → ℝ) (h : ℕ → ℝ)
    (hc : ∀ r, Continuous (g r)) :
    (∑ r ∈ range (m+1), windowAvg δ (g r)*h r) =
      windowAvg δ (fun p => ∑ r ∈ range (m+1), g r p*h r) := by
  have hi (r : ℕ) (_ : r ∈ range (m+1)) :
      IntegrableOn (fun p => g r p*h r) (Set.Ioc δ (1-δ)) :=
    ((hc r).mul continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  unfold windowAvg
  rw [integral_finsetSum _ hi,Finset.sum_div]
  apply sum_congr rfl
  intro r _
  rw [integral_mul_const]
  ring

theorem gamma_table (δ : ℝ) (m : ℕ) (h : ℕ → ℝ) :
    (∑ r ∈ range (m+1), gammaAt δ m r*h r) =
      windowAvg δ (fun p => bern p m h) := by
  unfold gammaAt
  rw [window_table δ m (fun r p => bern p m (hit r)) h (fun r => bern_continuous _ _)]
  simp_rw [bern_table]

theorem end_table (δ : ℝ) (m : ℕ) (h : ℕ → ℝ) :
    (∑ r ∈ range (m+1), endAt δ m r*h r) =
      (bern δ m h + bern (1-δ) m h)/2 := by
  unfold endAt
  simp_rw [div_mul_eq_mul_div,add_mul]
  rw [← Finset.sum_div,sum_add_distrib,bern_table,bern_table]

theorem forward_continuous (t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :
    Continuous (fun p => forwardTest p t xs h) :=
  (continuous_id'.sub continuous_const).mul
    (((tilt_continuous t xs h).sub (bern_continuous _ _)).div_const _)

theorem forward_table (δ t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :
    (∑ r ∈ range (xs.length+1), forwardAt δ t xs r*h r) =
      windowAvg δ (fun p => forwardTest p t xs h) := by
  unfold forwardAt
  rw [window_table δ _ (fun r p => forwardTest p t xs (hit r)) h
    (fun r => forward_continuous _ _ _)]
  congr 1
  funext p
  unfold forwardTest
  simp only [mul_assoc,div_mul_eq_mul_div,sub_mul (tilted _ _ _ _)]
  rw [← mul_sum,← Finset.sum_div,sum_sub_distrib,tilt_table,bern_table]

theorem tilted_sum (δ t : ℝ) (xs : List ℝ) (hd : δ < 1/2) :
    (∑ r ∈ range (xs.length+1), tiltedAt δ t xs r) = 1 := by
  have hh := window_table δ xs.length (fun r p => tilted p t xs (hit r)) (fun _ => 1)
    (fun r => tilt_continuous _ _ _)
  simp_rw [tilt_table,tilt_one,mul_one] at hh
  unfold tiltedAt
  rw [hh,windowAvg,setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : δ ≤ 1-δ),
    smul_eq_mul,mul_one,show 1-δ-δ=1-2*δ by ring,div_self (by linarith)]

theorem gamma_sum (δ : ℝ) (m : ℕ) (hd : δ < 1/2) :
    (∑ r ∈ range (m+1), gammaAt δ m r) = 1 := by
  simpa only [tiltedAt,at_zero,List.length_replicate,gammaAt] using
    tilted_sum δ 0 (List.replicate m (0:ℝ)) hd

theorem end_sum (δ : ℝ) (m : ℕ) :
    (∑ r ∈ range (m+1), endAt δ m r) = 1 := by
  have he (p : ℝ) : bern p m (fun _ => 1) = 1 := by
    simpa only [at_zero,List.length_replicate] using tilt_one p 0 (List.replicate m (0:ℝ))
  simpa [he] using end_table δ m (fun _ => 1)

theorem gamma_bounds {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) (m r : ℕ) (hr : r ≤ m) :
    0 ≤ gammaAt δ m r ∧ gammaAt δ m r ≤ 2/((m:ℝ)+1) := by
  have hw : 0 < 1-2*δ := by linarith
  have hf : IntegrableOn (fun p => bern p m (hit r)) (Set.Ioc (0:ℝ) 1) :=
    (bern_continuous m (hit r)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi : Set.Ioc δ (1-δ) ⊆ Set.Ioc (0:ℝ) 1 :=
    Set.Ioc_subset_Ioc hd.le (by linarith)
  have hn : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ bern x m (hit r) :=
    fun x hx => bern_atom_nonneg x ⟨hx.1.le,hx.2⟩ m r
  unfold gammaAt windowAvg
  refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Ioc (fun x hx => hn x (hi hx))) hw.le,?_⟩
  have h := setIntegral_mono_set hf (ae_restrict_of_forall_mem measurableSet_Ioc hn) (show Set.Ioc δ (1-δ) ≤ᵐ[volume] Set.Ioc 0 1 from Filter.Eventually.of_forall (fun _ hx => hi hx))
  have h1 := uniform_count m r hr
  rw [intervalIntegral.integral_of_le zero_le_one] at h1
  rw [h1] at h
  refine (div_le_div_of_nonneg_right h hw.le).trans ?_
  field_simp
  linarith

end Dropout

#print axioms Dropout.window_table
#print axioms Dropout.gamma_table
#print axioms Dropout.end_table
#print axioms Dropout.forward_continuous
#print axioms Dropout.forward_table
#print axioms Dropout.tilted_sum
#print axioms Dropout.gamma_sum
#print axioms Dropout.end_sum
#print axioms Dropout.gamma_bounds
