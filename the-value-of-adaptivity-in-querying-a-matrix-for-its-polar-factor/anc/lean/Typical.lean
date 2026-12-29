import PriorRisk
open Real MeasureTheory Filter Topology Finset
namespace Polar
noncomputable section
abbrev Input (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ
abbrev Draw := Σ n, Input n
variable {n : ℕ}

lemma exc_top {δ : ℝ} (hd : 0 ≤ δ) (S : Set (Input n)) (h : ∀ x, x ∈ S) :
    Exceptional S δ := by
  exact ⟨fun _ => 0,integrable_const _,fun _ => le_rfl,fun x hx => (hx (h x)).elim,
    by simpa using hd⟩

lemma exc_mono {δ : ℝ} {S T : Set (Input n)} (h : Exceptional S δ) (sub : S ⊆ T) :
    Exceptional T δ := by
  obtain ⟨b,ib,hb,hc,he⟩ := h
  exact ⟨b,ib,hb,fun x hx => hc _ (fun hs => hx (sub hs)),he⟩

lemma exc_inter {δ ε : ℝ} {S T : Set (Input n)}
    (h : Exceptional S δ) (g : Exceptional T ε) : Exceptional (S ∩ T) (δ+ε) := by
  obtain ⟨b,ib,hb,hc,he⟩ := h
  obtain ⟨d,id,hd,hdc,hde⟩ := g
  refine ⟨fun x => b x + d x,ib.add id,fun x => add_nonneg (hb _) (hd _),?_,?_⟩
  · intro x hx
    by_cases hs : x ∈ S
    · exact (hdc _ (fun ht => hx ⟨hs,ht⟩)).trans (le_add_of_nonneg_left (hb _))
    · exact (hc _ hs).trans (le_add_of_nonneg_right (hd _))
  · rw [integral_add ib id]
    exact add_le_add he hde

/-- Filter of events whose complements have vanishing outer probability. -/
def typical : Filter Draw where
  sets := {S | ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    Exceptional {x : Input n | (⟨n,x⟩ : Draw) ∈ S} δ}
  univ_sets := fun _ h => Eventually.of_forall fun _ => exc_top h.le _ fun _ => Set.mem_univ _
  sets_of_superset := fun h hs δ hd => (h δ hd).mono fun _ hx =>
    exc_mono hx fun _ hw => hs hw
  inter_sets := by
    intro S T h g δ hd
    filter_upwards [h (δ/2) (by positivity),g (δ/2) (by positivity)] with n a b
    have hh := exc_inter a b
    rw [add_halves] at hh
    exact hh

lemma typical_dim : Tendsto (fun x : Draw => dim x.1) typical atTop := by
  have ht : Tendsto dim atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  intro S h δ hd
  filter_upwards [ht h] with n hn
  exact exc_top hd.le _ fun _ => hn

lemma typical_index : Tendsto (fun x : Draw => x.1) typical atTop := by
  intro S h δ hd
  filter_upwards [h] with n hn
  exact exc_top hd.le _ fun _ => hn

lemma rs_square {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable (fun x => rsum t x ^ 2) (ensemble n) := by
  have eq (x : Input n) : rsum t x ^ 2 = ∑ i, ∑ j, axL t i x * axR t j x := by
    simp only [← mul_sum,← sum_mul,sum_r,sum_l ht,sq]
  simp_rw [eq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int_pair ht i j

lemma rs_centered {t : ℝ} (ht : 0 < t) (n : ℕ) :
    let m := ∫ x, rsum t x ∂ensemble n
    Integrable (fun x => (rsum t x-m)^2) (ensemble n) ∧
    (∫ x, (rsum t x-m)^2 ∂ensemble n) ≤ (1/t)^2 * dim n := by
  intro m
  have e (x : Input n) : (rsum t x-m)^2 = rsum t x ^2 - 2*m*rsum t x + m^2 := by ring
  simp_rw [e]
  have hi := (rs_int ht n).const_mul (2*m)
  have hs := rs_square ht n
  have hv := (rs_var ht n).2
  rw [stieltjes,mul_div_cancel₀ _ (dim_pos n).ne'] at hv
  refine ⟨(hs.sub hi).add (integrable_const _),?_⟩
  have hsub : Integrable (fun x => rsum t x ^2 - 2*m*rsum t x) (ensemble n) := hs.sub hi
  rw [integral_add hsub (integrable_const _),integral_sub hs hi,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  unfold m
  linarith only [hv]

def sampleAxis (t : ℝ) (x : Draw) := rsum t x.2 / dim x.1

theorem typical_axis {t : ℝ} (ht : 0 < t) :
    Tendsto (sampleAxis t) typical (𝓝 (mpRoot t)) := by
  have hs : Tendsto (fun x : Draw => stieltjes x.1 t) typical (𝓝 (mpRoot t)) :=
    (gaussian_axis_limit ht).comp typical_index
  have hh : Tendsto (fun x : Draw => sampleAxis t x - stieltjes x.1 t) typical (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he δ hd
    have ht' : Tendsto dim atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    filter_upwards [ht'.eventually (eventually_ge_atTop ((1/t)^2/(δ*ε^2)))] with n hn
    have hp := dim_pos n
    let m := ∫ x, rsum t x ∂ensemble n
    obtain ⟨hi,hb⟩ := rs_centered ht n
    refine ⟨fun x => (rsum t x-m)^2/(ε*dim n)^2,hi.div_const _,fun _ => by positivity,?_,?_⟩
    · intro x hx
      change ¬dist (rsum t x / dim n - m / dim n) 0 < ε at hx
      rw [Real.dist_eq,sub_zero,← sub_div,abs_div,abs_of_pos hp,not_lt,le_div_iff₀ hp] at hx
      rw [le_div_iff₀ (by positivity),one_mul]
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hx 2
    · rw [integral_div,div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hn
      exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hn hp.le])
  simpa using hh.add hs

end
end Polar

#print axioms Polar.exc_top
#print axioms Polar.exc_mono
#print axioms Polar.exc_inter
#print axioms Polar.typical_dim
#print axioms Polar.typical_index
#print axioms Polar.rs_square
#print axioms Polar.rs_centered
#print axioms Polar.typical_axis
