import Lean
import Gain
import FaceAux
import Mathlib.Analysis.Matrix.Spectrum
import Paper.SharpHighTarget
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Paper Sprint Positive
namespace Spectral
variable {T : ℕ}

def flipAt (i : Fin T) (x : Row T) : Row T := fun j => if j=i then !(x j) else x j
def flipEquiv (i : Fin T) : Row T ≃ Row T where
  toFun := flipAt i
  invFun := flipAt i
  left_inv x := by funext j; by_cases h : j=i <;> simp [flipAt,h]
  right_inv x := by funext j; by_cases h : j=i <;> simp [flipAt,h]

lemma face_total (S : Finset (Fin T)) (z : Row T) : ∑ y, faceMass S z y = 1 := by
  unfold faceMass
  rw [← Fintype.prod_sum (fun j b => if j ∈ S then (1/2:ℝ) else if b=z j then 1 else 0)]
  refine Finset.prod_eq_one (fun j _ => ?_)
  by_cases h : j ∈ S <;> simp [h]

lemma face_diag (S : Finset (Fin T)) (z : Row T) (i : Fin T) (hi : i ∈ S) (j : Fin T) :
    ∑ x, faceMass S z x * (sign (x i)*sign (x j)) = if j=i then 1 else 0 := by
  by_cases h : j=i
  · subst j
    have e (x : Row T) : sign (x i)*sign (x i)=1 := by cases x i <;> norm_num [sign]
    simp only [e,mul_one,face_total,ite_true]
  rw [ite_eq_right h]
  let f (x : Row T) := faceMass S z x * (sign (x i)*sign (x j))
  have hn (x : Row T) : f (flipEquiv i x) = - f x := by
    have he : faceMass S z (flipEquiv i x) = faceMass S z x := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k=i <;> simp [flipEquiv,flipAt,hk,hi]
    unfold f
    rw [he]
    cases hx : x i <;> cases hy : x j <;> simp [flipEquiv,flipAt,h,hx,hy,sign]
  have e := Equiv.sum_comp (flipEquiv i) f
  simp only [hn,Finset.sum_neg_distrib] at e
  change ∑ x, f x = 0
  linarith

lemma face_score (S : Finset (Fin T)) (z : Row T) (i : Fin T) (hi : i ∈ S) (v : Fin T → ℝ) :
    ∑ x, faceMass S z x * (sign (x i)*ip v (signs x)) = v i := by
  simp only [ip,signs,Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (j : Fin T) : ∑ x, faceMass S z x * (sign (x i)*(v j*sign (x j))) =
      v j * (if j=i then 1 else 0) := by
    rw [← face_diag S z i hi j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [e,mul_ite]

lemma face_lower (S : Finset (Fin T)) (z : Row T) (v : Fin T → ℝ) :
    ∑ i, (if i ∈ S then (v i)^2 else 0) ≤ ∑ x, faceMass S z x * (ip v (signs x))^2 := by
  let w (i : Fin T) := if i ∈ S then v i else 0
  have cross (u : Fin T → ℝ) :
      ∑ x, faceMass S z x * (ip w (signs x)*ip u (signs x)) = ∑ i, w i*u i := by
    simp only [show ∀ x, ip w (signs x) = ∑ i, w i*sign (x i) from fun _ => rfl,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ S
    · calc
        _ = w i * ∑ x, faceMass S z x * (sign (x i)*ip u (signs x)) := by
          rw [Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [face_score S z i h]
    · simp [w,h]
  have h : 0 ≤ ∑ x, faceMass S z x * (ip v (signs x)-ip w (signs x))^2 := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _)
    exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  have g (x : Row T) : faceMass S z x * (ip v (signs x)-ip w (signs x))^2 =
      faceMass S z x * (ip v (signs x))^2 + faceMass S z x * (ip w (signs x)*ip w (signs x))
      - 2*(faceMass S z x*(ip w (signs x)*ip v (signs x))) := by ring
  simp only [g,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cross] at h
  have e1 (i : Fin T) : w i * w i = if i ∈ S then (v i)^2 else 0 := by
    by_cases hi : i ∈ S <;> simp [w,hi,sq]
  have e2 (i : Fin T) : w i * v i = if i ∈ S then (v i)^2 else 0 := by
    by_cases hi : i ∈ S <;> simp [w,hi,sq]
  simp only [e1,e2] at h
  linarith

theorem face_covariance {Q : Channel T} {γ : ℝ} (hf : Faces Q γ) (v : Fin T → ℝ) :
    γ * ∑ i, v i ^2 ≤ ∑ x, uniformAverage Q x * (ip v (signs x))^2 := by
  obtain ⟨I,inst,π,S,z,hn,_,hp,hf⟩ := hf
  simp only [hp,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (face_lower (S i) (z i) v) (hn i)) |>.trans_eq ?_)
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun i t => π i * (if t ∈ S i then v t ^2 else 0))]
    apply Finset.sum_le_sum
    intro j _
    have he := mul_le_mul_of_nonneg_right (hf j) (sq_nonneg (v j))
    simpa only [Finset.sum_mul,ite_mul,zero_mul,mul_ite,mul_zero] using he
  · simp only [Finset.mul_sum]

#print axioms face_covariance
end Spectral
end

set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open Paper Sprint Positive
namespace Spectral
variable {T : ℕ}

def cov (Q : Channel T) : _root_.Matrix (Fin T) (Fin T) ℝ :=
  fun i j => ∑ y, uniformAverage Q y * (sign (y i)*sign (y j))

lemma cov_hermitian (Q : Channel T) : (cov Q).IsHermitian := by
  ext i j
  simp [cov,mul_comm]

lemma diag_one (Q : Channel T) (i : Fin T) : cov Q i i = 1 := by
  have e (x : Row T) : sign (x i)*sign (x i)=1 := by cases x i <;> norm_num [sign]
  simp only [cov,e,mul_one]
  unfold uniformAverage
  rw [← Finset.sum_div,Finset.sum_comm]
  simp [Channel.mass]

lemma quadratic (Q : Channel T) (v : Fin T → ℝ) :
    (∑ x, uniformAverage Q x * ip v (signs x)^2) = ∑ i, v i * ip (cov Q i) v := by
  simp only [ip,signs,sq,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [cov,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (Q : Channel T)
def U (i a : Fin T) : ℝ := (cov_hermitian Q).eigenvectorBasis a i
def ev := (cov_hermitian Q).eigenvalues

lemma col (a b : Fin T) : ∑ i, U Q i a * U Q i b = if a=b then 1 else 0 := by
  have h := congrArg (fun m : _root_.Matrix (Fin T) (Fin T) ℝ => m a b)
    (Unitary.coe_star_mul_self (cov_hermitian Q).eigenvectorUnitary)
  simpa [Matrix.mul_apply,Matrix.one_apply,U] using h

lemma row (i j : Fin T) : ∑ a, U Q i a * U Q j a = if i=j then 1 else 0 := by
  have h := congrArg (fun m : _root_.Matrix (Fin T) (Fin T) ℝ => m i j)
    (Unitary.coe_mul_star_self (cov_hermitian Q).eigenvectorUnitary)
  simpa [Matrix.mul_apply,Matrix.one_apply,U] using h

lemma eigen (i a : Fin T) : ∑ j, cov Q i j * U Q j a = ev Q a * U Q i a := by
  have h := congrFun ((cov_hermitian Q).mulVec_eigenvectorBasis a) i
  exact h

def form (w : Fin T → ℝ) (i j : Fin T) := ∑ a, w a * U Q i a * U Q j a

lemma expand (i j : Fin T) : cov Q i j = form Q (ev Q) i j := by
  simp only [form,← eigen,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,row,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']

lemma multiply (v w : Fin T → ℝ) (i j : Fin T) :
    ip (form Q v i) (form Q w j) = form Q (fun a => v a*w a) i j := by
  simp only [ip,form,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  have e (b : Fin T) :
      (∑ k, v a * U Q i a * U Q k a * (w b * U Q j b * U Q k b)) =
        (v a * w b * U Q i a * U Q j b) * (if a=b then 1 else 0) := by
    rw [← col Q a b,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [e,mul_ite]

lemma trace_form (v : Fin T → ℝ) : (∑ i, form Q v i i) = ∑ a, v a := by
  simp only [form,mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,col]

#print axioms expand
end Spectral
end

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Paper Sprint Positive
namespace Spectral
variable {T : ℕ} {Q : Channel T} {γ K : ℝ}

lemma floor_ev (hf : Faces Q γ) (a : Fin T) : γ ≤ ev Q a := by
  have h := face_covariance hf (fun i => U Q i a)
  rw [quadratic] at h
  have e (i : Fin T) : ip (cov Q i) (fun j => U Q j a) = ev Q a * U Q i a := eigen Q i a
  have he (i : Fin T) : U Q i a * (ev Q a * U Q i a) = ev Q a * (U Q i a * U Q i a) := by ring
  simpa only [sq,e,he,← Finset.mul_sum,col,ite_true,mul_one] using h

variable (Q K) in
def keep (a : Fin T) : ℝ := if ev Q a ≤ K then 1 else 0
variable (Q K) in
def H := form Q (keep Q K)
variable (Q K) in
def low := form Q (fun a => ev Q a * keep Q K a)
variable (Q K) in
def d (i : Fin T) := low Q K i i
variable (Q K) in
def tail := ∑ a, if K < ev Q a then ev Q a else 0

lemma proj (Q : Channel T) (K : ℝ) (i j : Fin T) :
    ip (H Q K i) (H Q K j) = H Q K i j := by
  unfold H
  rw [multiply]
  have h : (fun a => keep Q K a * keep Q K a) = keep Q K := by
    funext a; unfold keep; split <;> norm_num
  rw [h]

lemma cov_proj (Q : Channel T) (K : ℝ) (i j : Fin T) :
    ip (cov Q i) (H Q K j) = low Q K i j := by
  rw [show cov Q i = form Q (ev Q) i from funext (expand Q i)]
  exact multiply Q (ev Q) (keep Q K) i j

lemma low_proj (Q : Channel T) (K : ℝ) (i j : Fin T) :
    ip (low Q K i) (H Q K j) = low Q K i j := by
  unfold low H
  rw [multiply]
  have h : (fun a => ev Q a * keep Q K a * keep Q K a) =
      (fun a => ev Q a * keep Q K a) := by
    funext a; unfold keep; split <;> ring
  rw [h]

theorem projected_variance (Q : Channel T) (K : ℝ) (i : Fin T) :
    ∑ y, uniformAverage Q y * ip (H Q K i) (signs y)^2 = d Q K i := by
  rw [quadratic]
  simp only [cov_proj]
  have he (j : Fin T) : H Q K i j * low Q K j i = low Q K i j * H Q K i j := by
    have h : low Q K j i = low Q K i j := by
      unfold low form
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h,mul_comm]
  simp only [he]
  exact low_proj Q K i i

lemma map_order (Q : Channel T) {v w : Fin T → ℝ} (h : ∀ a, v a ≤ w a) (i : Fin T) :
    form Q v i i ≤ form Q w i i := by
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_right (h a) (mul_self_nonneg _)

lemma proj_le (Q : Channel T) (K : ℝ) (i : Fin T) : H Q K i i ≤ 1 := by
  have h := map_order Q (v:=keep Q K) (w:=fun _ => 1)
    (fun a => by unfold keep; split <;> norm_num) i
  simpa only [H,form,one_mul,row,ite_true] using h

lemma proj_ge (hf : Faces Q γ) (hg : 0 < γ) (hk : 0 < K) (i : Fin T) :
    1-1/K ≤ H Q K i i := by
  have h := map_order Q (v:=fun a => K*(1-keep Q K a)) (w:=ev Q)
    (fun a => by unfold keep; split <;> linarith [floor_ev hf a]) i
  rw [← expand,diag_one] at h
  have e : form Q (fun a => K*(1-keep Q K a)) i i = K*(1-H Q K i i) := by
    have he : ∑ a, U Q i a * U Q i a = 1 := by simp [row]
    unfold H form
    conv_rhs => rw [← he]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h
  have h' := (le_div_iff₀ hk).mpr (by linarith : (1-H Q K i i)*K ≤ 1)
  linarith

theorem bounds (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (i : Fin T) :
    γ/2 ≤ d Q K i ∧ d Q K i ≤ 1 := by
  constructor
  · have h := face_covariance hf (H Q K i)
    rw [projected_variance] at h
    have he : (∑ j, H Q K i j ^2) = H Q K i i := by simp only [sq]; exact proj Q K i i
    rw [he] at h
    have hK : 0 < K := by linarith
    have hu : 1/K ≤ 1/2 := by rw [div_le_div_iff₀ hK (by norm_num : (0:ℝ)<2)];linarith
    linarith only [h,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ H Q K i i by linarith [proj_ge hf hg hK i]) hg.le]
  · refine le_trans (map_order Q (w:=ev Q) (v:=fun a => ev Q a*keep Q K a)
      (fun a => by unfold keep; split <;> linarith [floor_ev hf a]) i) ?_
    rw [← expand,diag_one]

theorem deficit (Q : Channel T) (K : ℝ) : (∑ i, (1-d Q K i)) = tail Q K := by
  have g (i : Fin T) : (1:ℝ) = form Q (ev Q) i i := (diag_one Q i).symm.trans (expand Q i i)
  simp only [Finset.sum_sub_distrib,d,low,trace_form]
  rw [Finset.sum_congr rfl (fun i _ => g i),trace_form,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold keep
  by_cases h : ev Q a ≤ K
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem fourth_bound (Q : Channel T) (K : ℝ) :
    (∑ i, ∑ y, uniformAverage Q y * ip (H Q K i) (signs y)^4)^2 ≤ (T:ℝ)*fourth Q :=
  projected_fourth Q _ (projection_rows _ (proj Q K) (proj_le Q K))

#print axioms bounds
#print axioms deficit
#print axioms projected_variance
end Spectral
end

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open Paper Sprint Filter Topology
namespace Spectral
variable {T : ℕ} {Q : Channel T} {γ ε K : ℝ} {μ : Fin T → ℝ}

/-- The variance-normalized gain at the truncated coordinate. -/
def q (Q : Channel T) (K : ℝ) (μ : Fin T → ℝ) (i : Fin T) :=
  Real.sqrt T * μ i / Real.sqrt (d Q K i)

lemma gain_energy (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K)
    (hp : PureLDP Q ε) (hc : Calibrated Q μ) :
    (γ/2) * (∑ i, q Q K μ i ^2) ≤ (T:ℝ)*(Real.exp ε-1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (calibrated_gain_energy Q μ ε hp hc)
    (Nat.cast_nonneg T : 0 ≤ (T:ℝ)))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (bounds hf hg hk i).1
  have hd : 0 < d Q K i := by linarith
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rw [q,div_pow,mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt (Nat.cast_nonneg T)]
  field_simp

lemma root_loss {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1-Real.sqrt x)^2 ≤ 1-x := by
  have h := Real.sqrt_le_one.mpr hu
  nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg x]

/-- Sharp error bound for the mean. The factor uses the actual trace above K. -/
theorem gain_gap (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K)
    (hp : PureLDP Q ε) (hc : Calibrated Q μ) (ht : 0 < T) :
    γ/2 * ((∑ i, q Q K μ i)/(T:ℝ) - (∑ i, μ i)/Real.sqrt T)^2 ≤
      (Real.exp ε-1) * (tail Q K / T) := by
  have hT : 0 < (T:ℝ) := by exact_mod_cast ht
  have hi (i : Fin T) : 0 < d Q K i := by linarith [(bounds hf hg hk i).1]
  let f (i : Fin T) := 1-Real.sqrt (d Q K i)
  have hf' : ∑ i, f i^2 ≤ tail Q K := by
    rw [← deficit]
    exact Finset.sum_le_sum fun i _ => root_loss (hi i).le (bounds hf hg hk i).2
  have he : (∑ i, q Q K μ i)/(T:ℝ) - (∑ i, μ i)/Real.sqrt T =
      (∑ i, q Q K μ i * f i)/(T:ℝ) := by
    simp only [Finset.sum_div,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : 0 < Real.sqrt (d Q K i) := Real.sqrt_pos.mpr (hi i)
    have ht' : 0 < Real.sqrt T := by positivity
    unfold q f
    field_simp
    ring_nf
    simp only [Real.sq_sqrt hT.le]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (q Q K μ) f
  have h := mul_le_mul (gain_energy hf hg hk hp hc) hf' (by positivity)
    (le_trans (by positivity) (gain_energy hf hg hk hp hc))
  rw [he,div_pow,← mul_div_assoc]
  refine le_trans (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left cs (show 0 ≤ γ/2 by positivity)).trans
      ((mul_assoc _ _ _).symm.le.trans h)) (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp)

section Sequence
variable {N t : ℕ → ℕ} {P : ∀ j, Channel (t j)} {m : ∀ j, Fin (t j) → ℝ} {k : ℕ}

/-- Uniform integrability of eigenvalue mass, with the cutoff chosen first. -/
def S (P : ∀ j, Channel (t j)) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ K : ℝ in atTop, ∀ᶠ j in atTop, tail (P j) K / (t j:ℝ) ≤ η

theorem normalized_upper (he : 0 < ε) (hg : 0 < γ) (hk : 0 < k)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop) (ht' : Tendsto t atTop atTop)
    (hp : ∀ j, PureLDP (P j) ε) (hc : ∀ j, Calibrated (P j) (m j))
    (hf : ∀ᶠ j in atTop, Faces (P j) γ) (hs : S P)
    (hD : StaticOrderTarget k N (fun j => D (P j) (N j))) :
    ∀ c : ℝ, gaussianMomentValue ε k < c → ∀ᶠ K : ℝ in atTop, ∀ᶠ j in atTop,
      (∑ i, q (P j) K (m j) i) / (t j:ℝ) < c := by
  intro c hc'
  obtain ⟨b,hb,hbc⟩ := exists_between hc'
  have hLeak (hk₂ : 2 ≤ k) : Asymptotics.IsLittleO atTop
      (fun j => D (P j) (N j)) (fun j => (N j : ℝ)^(1-(k : ℝ)/2)) := by
    rcases hD with h | h
    · omega
    · exact h.2
  rw [gaussianMomentValue_eq_capacity he.le] at hb
  have hraw := gaussianMomentCapacity_upper_gain_eventually_along he hk N hn t ht ht' P m
    hp hc hLeak b hb
  have hr : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr he)
  have hpos : 0 < c-b := sub_pos.mpr hbc
  filter_upwards [eventually_ge_atTop (2:ℝ),hs (γ/2*(c-b)^2/(Real.exp ε-1))
    (by positivity)] with K hK htail
  filter_upwards [hf,hraw,htail] with j hj hj' hu
  have g := (gain_gap hj hg hK (hp j) (hc j) (ht j)).trans
    (mul_le_mul_of_nonneg_left hu hr.le)
  rw [mul_div_cancel₀ _ hr.ne'] at g
  have hsq := le_of_mul_le_mul_left g (by positivity : 0 < γ/2)
  have h := le_of_sq_le_sq hsq hpos.le
  linarith only [h,hj']

end Sequence
#print axioms gain_gap
#print axioms normalized_upper
end Spectral
end

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Paper Sprint Positive Filter Topology
namespace Spectral
variable {T : ℕ} (Q : Channel T)

lemma cov_norm : (∑ i, ∑ j, (cov Q i j)^2) = ∑ a, (ev Q a)^2 := by
  rw [← trace_form Q (fun a => (ev Q a)^2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [expand Q,sq]
  exact multiply Q (ev Q) (ev Q) i i

lemma cov_overlap :
    ∑ a, (ev Q a)^2 =
      ∑ x, uniformAverage Q x * (∑ y, uniformAverage Q y * dot x y ^2) := by
  rw [← cov_norm]
  have e (x : Row T) : (∑ y, uniformAverage Q y * dot x y ^2) =
      ∑ i, ∑ j, cov Q i j * (sign (x i)*sign (x j)) := by
    rw [show (∑ y, uniformAverage Q y * dot x y ^2) =
      ∑ i, signs x i * ip (cov Q i) (signs x) from quadratic Q (signs x)]
    simp only [ip,signs,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun x i => ∑ j, uniformAverage Q x *
    (cov Q i j * (sign (x i) * sign (x j))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [sq]
  exact (congrArg (fun r => cov Q i j * r)
    (show cov Q i j = ∑ x, uniformAverage Q x * (sign (x i) * sign (x j)) from rfl)).trans
      (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

lemma trace_fourth : (∑ a, (ev Q a)^2)^2 ≤ fourth Q := by
  let w (p : Row T × Row T) := uniformAverage Q p.1 * uniformAverage Q p.2
  let f (p : Row T × Row T) := dot p.1 p.2
  have hw (p : Row T × Row T) : 0 ≤ w p :=
    mul_nonneg (uniformAverage_nonneg Q _) (uniformAverage_nonneg Q _)
  have hm : ∑ x, uniformAverage Q x = 1 := by
    unfold uniformAverage
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [Channel.mass]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (f:=w) (g:=fun p => w p*f p^4) (r:=fun p => w p*f p^2)
    (fun p _ => hw p) (fun p _ => mul_nonneg (hw p) (by positivity)) (fun _ _ => le_of_eq (by ring))
  rw [cov_overlap]
  simpa only [Fintype.sum_prod_type,w,f,mul_assoc,← Finset.mul_sum,hm,mul_one,one_mul,fourth] using h

lemma tail_estimate {K : ℝ} (hk : 0 < K) : K*tail Q K ≤ ∑ a, ev Q a ^2 := by
  unfold tail
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · next h => exact (mul_le_mul_of_nonneg_right h.le (hk.trans h).le).trans_eq (sq _).symm
  · simp [sq_nonneg]

theorem tail_fourth {K : ℝ} (hk : 0 < K) :
    (K*tail Q K)^2 ≤ fourth Q := by
  have h : 0 ≤ tail Q K := Finset.sum_nonneg fun i _ => by
    split
    · next h => exact (hk.trans h).le
    · exact le_rfl
  exact (pow_le_pow_left₀ (mul_nonneg hk.le h) (tail_estimate Q hk) 2).trans (trace_fourth Q)

theorem of_fourth {t : ℕ → ℕ} {P : ∀ j, Channel (t j)} {L : ℝ}
    (ht : ∀ j, 0 < t j)
    (h4 : ∀ᶠ j in atTop, fourth (P j) ≤ L*(t j:ℝ)^2) : S P := by
  intro η he
  filter_upwards [eventually_gt_atTop (Real.sqrt L / η)] with K hK
  have hk : 0 < K := lt_of_le_of_lt (by positivity) hK
  filter_upwards [h4] with j hj
  have h := (tail_fourth (P j) hk).trans hj
  have ht' : 0 < (t j:ℝ) := by exact_mod_cast ht j
  have hh : K * tail (P j) K ≤ Real.sqrt L * (t j:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    conv_rhs => rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right (show L ≤ (Real.sqrt L)^2 by
      rcases le_total 0 L with hL|hL
      · rw [Real.sq_sqrt hL]
      · exact hL.trans (sq_nonneg _)) (by positivity))
  apply (div_le_iff₀ ht').mpr
  apply le_of_mul_le_mul_left _ hk
  rw [← mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hK).le ht'.le)

#print axioms tail_fourth
#print axioms of_fourth
end Spectral
end

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Paper Sprint Filter Topology
namespace Spectral

section
variable {T : ℕ}
def below (v : Fin T → ℝ) (b : ℝ) := Finset.univ.filter (fun i => v i < b)
def band (v : Fin T → ℝ) (l r : ℝ) := (below v r) \ (below v l)
def fraction (v : Fin T → ℝ) (b : ℝ) := ((below v b).card:ℝ)/T

lemma markov {v : Fin T → ℝ} {b : ℝ} (ht : 0 < T) (hv : ∀ i, 0 ≤ v i) :
    b*(1-fraction v b) ≤ (∑ i, v i)/(T:ℝ) := by
  have h (i : Fin T) : b - (if v i < b then b else 0) ≤ v i := by
    split <;> linarith [hv i]
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at g
  have hT : 0 < (T:ℝ) := by exact_mod_cast ht
  refine le_trans ?_ (div_le_div_of_nonneg_right g hT.le)
  unfold fraction below
  exact le_of_eq (by field_simp)

lemma freq_mono (v : Fin T → ℝ) {x y : ℝ} (h : x ≤ y) : fraction v x ≤ fraction v y := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi).2.trans_le h⟩

lemma band_eq (v : Fin T → ℝ) {l r : ℝ} (h : l ≤ r) :
    ((band v l r).card:ℝ)/T = fraction v r - fraction v l := by
  have he : below v l ⊆ below v r := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi).2.trans_le h⟩
  rw [band,Finset.card_sdiff_of_subset he,Nat.cast_sub (Finset.card_le_card he)]
  unfold fraction
  ring
end

variable {t : ℕ → ℕ}
def thick (v : ∀ j, Fin (t j) → ℝ) (b : ℝ) :=
  ∃ α : ℝ, 0 < α ∧ ∃ᶠ j in atTop, α ≤ fraction (v j) b

theorem threshold (v : ∀ j, Fin (t j) → ℝ) (ht : ∀ j, 0 < t j)
    (hv : ∀ᶠ j in atTop, ∀ i, 0 ≤ v j i)
    {a c : ℝ} (hac : a < c) (hc : 0 < c)
    (hm : ∀ᶠ j in atTop, (∑ i, v j i) / (t j:ℝ) ≤ a) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ c ∧ ∀ η : ℝ, 0 < η →
      Tendsto (fun j => fraction (v j) (b-η)) atTop (𝓝 0) ∧
      ∃ α : ℝ, 0 < α ∧ ∃ᶠ j in atTop,
        α ≤ ((band (v j) (b-η) (b+η)).card:ℝ)/t j := by
  let G := {b : ℝ | thick v b}
  have hG : c ∈ G := by
    refine ⟨(c-a)/c,div_pos (sub_pos.mpr hac) hc,Eventually.frequently ?_⟩
    filter_upwards [hv,hm] with j hj hu
    rw [div_le_iff₀ hc]
    linarith only [(markov (b:=c) (ht j) hj).trans hu]
  have hn : G.Nonempty := ⟨c,hG⟩
  have h0 : 0 ∈ lowerBounds G := by
    intro y hy
    obtain ⟨α,ha,h⟩ := hy
    obtain ⟨j,hj,hj'⟩ := (h.and_eventually hv).exists
    by_contra! he
    have hz : below (v j) y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (lt_of_lt_of_le he (hj' i)).not_ge (Finset.mem_filter.mp hi).2.le
    simp [fraction,hz] at hj
    exact ha.not_ge hj
  have hb : BddBelow G := ⟨0,h0⟩
  let b := sInf G
  refine ⟨b,le_csInf hn h0,csInf_le hb hG,?_⟩
  intro η hη
  have hl : Tendsto (fun j => fraction (v j) (b-η)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro w hw
      exact Eventually.of_forall fun j => hw.trans_le (by unfold fraction;positivity)
    intro w hw
    by_contra h
    have hmem : b-η ∈ G := ⟨w,hw,(not_eventually.mp h).mono fun _ e => le_of_not_gt e⟩
    exact (sub_lt_self b hη).not_ge (csInf_le hb hmem)
  refine ⟨hl,?_⟩
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hn (show sInf G < b+η by unfold b; linarith)
  obtain ⟨α,ha,h⟩ := hx
  have hα : 0 < α/2 := by positivity
  refine ⟨α/2,hα,?_⟩
  refine (h.and_eventually (hl.eventually (gt_mem_nhds hα))).mono ?_
  intro j hj
  rw [band_eq _ (show b-η ≤ b+η by linarith)]
  linarith only [hj.1.trans (freq_mono (v j) hx'.le),hj.2]

theorem calibrated_band {N : ℕ → ℕ} {P : ∀ j, Channel (t j)}
    {m : ∀ j, Fin (t j) → ℝ} {k : ℕ} {ε γ : ℝ}
    (he : 0 < ε) (hg : 0 < γ) (hk : 0 < k)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop) (ht' : Tendsto t atTop atTop)
    (hp : ∀ j, PureLDP (P j) ε) (hc : ∀ j, Calibrated (P j) (m j))
    (hf : ∀ᶠ j in atTop, Faces (P j) γ) (hs : S P)
    (hD : StaticOrderTarget k N (fun j => D (P j) (N j))) :
    ∀ c : ℝ, gaussianMomentValue ε k < c → ∀ᶠ K : ℝ in atTop,
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ c ∧ ∀ η : ℝ, 0 < η →
        Tendsto (fun j => fraction (q (P j) K (m j)) (b-η)) atTop (𝓝 0) ∧
        ∃ α : ℝ, 0 < α ∧ ∃ᶠ j in atTop,
          α ≤ ((band (q (P j) K (m j)) (b-η) (b+η)).card:ℝ)/t j := by
  intro c h
  obtain ⟨a,ha,hac⟩ := exists_between h
  filter_upwards [normalized_upper he hg hk ht hn ht' hp hc hf hs hD a ha] with K hK
  refine threshold (fun j => q (P j) K (m j)) ht (Eventually.of_forall ?_) hac
    ((gaussianMomentValue_positive_attained he hk).1.trans h) (hK.mono fun _ hj => hj.le)
  intro j i
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ((hc j) i).1.le) (Real.sqrt_nonneg _)

#print axioms calibrated_band
#print axioms threshold
end Spectral
end

