import CutGeometry
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Paper Sprint Positive Filter Topology
namespace Spectral
variable {T : ℕ} {Q : Channel T} {γ K h : ℝ} {μ : Fin T → ℝ}

lemma low_cs (hf : Faces Q γ) (hg : 0 < γ) (K : ℝ) (i j : Fin T) :
    (low Q K i j)^2 ≤ d Q K i * d Q K j := by
  let w := fun a => ev Q a * keep Q K a
  have hw (a : Fin T) : 0 ≤ w a := mul_nonneg (hg.trans_le (floor_ev hf a)).le
    (by unfold keep;split <;> norm_num)
  have nn (i a : Fin T) : 0 ≤ w a * U Q i a * U Q i a := by
    rw [mul_assoc]
    exact mul_nonneg (hw a) (mul_self_nonneg _)
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s:=Finset.univ) (f:=fun a => w a * U Q i a * U Q i a)
    (g:=fun a => w a * U Q j a * U Q j a)
    (r:=fun a => w a * U Q i a * U Q j a)
    (fun a _ => nn i a) (fun a _ => nn j a) (fun _ _ => le_of_eq (by ring))

def corr (Q : Channel T) (K : ℝ) (i j : Fin T) :=
  low Q K i j / (Real.sqrt (d Q K i) * Real.sqrt (d Q K j))

lemma pos_d (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (i : Fin T) : 0 < d Q K i :=
  lt_of_lt_of_le (by positivity) (bounds hf hg hk i).1

lemma corr_le (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (i j : Fin T) :
    |corr Q K i j| ≤ 1 := by
  have hi := pos_d hf hg hk i
  have hj := pos_d hf hg hk j
  unfold corr
  rw [abs_div,abs_of_pos (show 0 < Real.sqrt (d Q K i)*Real.sqrt (d Q K j) by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hi.le,Real.sq_sqrt hj.le]
  exact low_cs hf hg K i j

def attenuate (h x : ℝ) := if x < h then 0 else h/x

lemma attenuate_le (hh : 0 < h) (x : ℝ) : |attenuate h x| ≤ 1 := by
  unfold attenuate
  split
  · simp
  · next he =>
    have hx := hh.trans_le (le_of_not_gt he)
    rw [abs_of_pos (by positivity),div_le_iff₀ hx,one_mul]
    exact le_of_not_gt he

def means (Q : Channel T) (K : ℝ) (μ : Fin T → ℝ) (h : ℝ) (i j : Fin T) :=
  attenuate h (q Q K μ i) * corr Q K i j

theorem feasible (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (hh : 0 < h) (i j : Fin T) :
    |means Q K μ h i j| ≤ 1 := by
  rw [means,abs_mul]
  exact (mul_le_mul (attenuate_le hh _) (corr_le hf hg hk i j) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)

theorem signal (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K)
    {i : Fin T} (hi : h ≤ q Q K μ i) : means Q K μ h i i = h / q Q K μ i := by
  have hd := pos_d hf hg hk i
  rw [means,attenuate,ite_eq_right (not_lt.mpr hi),corr,Real.mul_self_sqrt hd.le,
    show low Q K i i = d Q K i from rfl,div_self hd.ne',mul_one]

theorem match_moment (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (hh : 0 < h)
    {i : Fin T} (hi : h ≤ q Q K μ i) (j : Fin T) :
    Real.sqrt T * μ i * means Q K μ h i j =
      h * low Q K i j / Real.sqrt (d Q K j) := by
  have hx : 0 < q Q K μ i := hh.trans_le hi
  have he : Real.sqrt T * μ i = q Q K μ i * Real.sqrt (d Q K i) :=
    (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pos_d hf hg hk i)).ne').symm
  rw [he,means,attenuate,ite_eq_right (not_lt.mpr hi),corr]
  have hi' := pos_d hf hg hk i
  have hj' := pos_d hf hg hk j
  field_simp

lemma rescale (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K)
    (v : Fin T → ℝ) :
    γ/2 * norm2 (fun i => v i / Real.sqrt (d Q K i)) ≤ norm2 v := by
  unfold norm2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hd := pos_d hf hg hk i
  rw [div_pow,Real.sq_sqrt hd.le]
  exact (mul_le_mul_of_nonneg_right (bounds hf hg hk i).1
    (show 0 ≤ v i^2/d Q K i by positivity)).trans_eq (by field_simp)

theorem mean_op (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (hh : 0 < h)
    (μ : Fin T → ℝ) (v : Fin T → ℝ) :
    norm2 (act (means Q K μ h) v) ≤ (2*K/γ)^2 * norm2 v := by
  let z := fun i => v i / Real.sqrt (d Q K i)
  let y := act (low Q K) z
  have e (i : Fin T) : act (means Q K μ h) v i =
      attenuate h (q Q K μ i) * (y i / Real.sqrt (d Q K i)) := by
    simp only [act,ip,means,corr,y,z,Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he : norm2 (act (means Q K μ h) v) ≤ norm2 (fun i => y i / Real.sqrt (d Q K i)) := by
    unfold norm2
    apply Finset.sum_le_sum
    intro i _
    rw [e,mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa using (pow_le_pow_left₀ (abs_nonneg _) (attenuate_le hh (q Q K μ i)) 2)
  have ha : γ/2*norm2 (act (means Q K μ h) v) ≤ K^2 * norm2 z :=
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ γ/2)).trans
      ((rescale hf hg hk y).trans (low_norm hf hg (by linarith) z))
  have hb := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ γ/2)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (rescale hf hg hk v) (sq_nonneg K) :
      γ/2 * (K^2 * norm2 z) ≤ K^2 * norm2 v)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < γ/2)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < γ/2)
  exact hb.trans_eq (by field_simp)

def mismatch (Q : Channel T) (K : ℝ) (μ : Fin T → ℝ) (h : ℝ) (i j : Fin T) :=
  Real.sqrt T * μ i * means Q K μ h i j - h * low Q K i j / Real.sqrt (d Q K j)

theorem mismatch_bound (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (hh : 0 < h)
    (μ : Fin T → ℝ) :
    γ/2 * (∑ j, ∑ i, mismatch Q K μ h i j ^2) ≤
      h^2 * (((below (q Q K μ) h).card:ℝ) * K^2) := by
  let E := below (q Q K μ) h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (missing_rows hf hg (by linarith : 0 < K) E) (sq_nonneg h))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold E below
  rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : q Q K μ i < h
  · have hd := pos_d hf hg hk j
    rw [mismatch,means,attenuate,ite_eq_left hi,zero_mul,mul_zero,zero_sub,neg_sq,
      div_pow,Real.sq_sqrt hd.le,mul_pow,ite_eq_left hi]
    exact (mul_le_mul_of_nonneg_right (bounds hf hg hk j).1 (by positivity :
      0 ≤ h^2 * (low Q K i j)^2 / d Q K j)).trans_eq (by field_simp)
  · simp only [mismatch,match_moment hf hg hk hh (le_of_not_gt hi),sub_self,ite_eq_right hi]
    simp

#print axioms mismatch_bound
#print axioms feasible
#print axioms signal
#print axioms match_moment
#print axioms mean_op
end Spectral
