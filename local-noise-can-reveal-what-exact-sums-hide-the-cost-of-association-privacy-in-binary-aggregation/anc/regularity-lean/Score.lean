import Overlap
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

def project (y : Row T) (s : Fin T → ℝ) := (∑ k, sign (y k) * s k) / T

def form (j : Fin T) (s t : Fin T → ℝ) : ℝ :=
  project (F.u j) s * project (F.u j) t - project (F.v j) s * project (F.v j) t +
  19 / T * ∑ i, F.tau i *
    (project (F.u i) s * project (F.u i) t + project (F.v i) s * project (F.v i) t)

def signs (x : Row T) : Fin T → ℝ := fun k => sign (x k)
def score (j : Fin T) (y : Row T) := form F j (signs y) (signs y)
def observed (c : Counts n T) : Fin T → ℝ := fun k => 2*(c k).val - (n:ℝ)
def statistic (j : Fin T) (c : Counts n T) := form F j (observed c) (observed c)
def decoder (n : ℕ) : JointDecoder n T :=
  fun j c => (1+(85/100)*p.a*statistic F j c)/2

def power (x y : Row T) := dot x y ^ 2 / ((T:ℝ)^2)
lemma scorePower (j : Fin T) (y : Row T) :
    score F j y = power (F.u j) y - power (F.v j) y +
     19/T * ∑ i, F.tau i * (power (F.u i) y + power (F.v i) y) := by
  simp only [score,form,power,project,signs,dot, sq, div_mul_div_comm]

lemma selfPower {u : Book T} (hu : ortho u) (ht : 0 < T) (j i : Fin T) :
    power (u j) (u i) = if i=j then 1 else 0 := by
  have h : (T:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [power,hu]
  by_cases he : i=j
  · simp [he,h]
  · simp [he, Ne.symm he]

lemma crossPower (j i : Fin T) : power (F.u j) (F.v i) = 1 / T ∧
    power (F.v j) (F.u i) = 1 / T := by
  unfold power
  rw [F.cross, dot_symm (F.v j), F.cross]
  by_cases h : (T:ℝ)=0
  · simp [h]
  · constructor <;> field_simp

include ht in
lemma scores (j i : Fin T) :
    score F j (F.u i) = ((if i=j then 1 else 0) - 1/(T:ℝ)) + 19/T * F.tau i ∧
    score F j (F.v i) = -((if i=j then 1 else 0) - 1/(T:ℝ)) + 19/T * F.tau i := by
  have h (k : Fin T) := (crossPower F k i).1
  have g (k : Fin T) := (crossPower F k i).2
  simp only [scorePower,selfPower F.hu ht,selfPower F.hv ht,h,g,mul_add,mul_ite,
    mul_one,mul_zero,Finset.sum_add_distrib,← Finset.sum_mul,F.balance,zero_mul,
    Fintype.sum_ite_eq]
  constructor <;> ring

lemma fairScore (j : Fin T) : (∑ y, score F j y) = 0 := by
  have e (x : Row T) : (∑ y, power x y) = (T:ℝ)*Fintype.card (Row T)/T^2 := by
    unfold power; rw [← Finset.sum_div,dot2_fair]
  simp only [scorePower,Finset.sum_add_distrib, Finset.sum_sub_distrib, e, sub_self, zero_add]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,e,← Finset.sum_mul,F.balance,
    zero_mul,mul_zero]

theorem scoreMean (x : Row T) (j : Fin T) :
    ∑ y, (channel F p ht).weight x y * score F j y =
      ((931/1000)*p.a/T) * sign (x j) := by
  have hp := p.pos
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have he (y : Row T) : score F j (neg y) = score F j y := by
    simp only [scorePower,power,dot_neg,neg_sq]
  change (∑ y, wt F p.a x y * score F j y) = _
  rw [even_formula F p.a x _ he, fairScore,zero_div,add_zero,Finset.mul_sum]
  have eq := correctBias (signs x) F.tau F.balance F.unit j
    (95/100*p.a) (5/100*p.a) (by positivity) (by simp [h.ne'])
  simp only [Fintype.card_fin, signs] at eq
  refine Eq.trans ?_ ((congrArg (fun z : ℝ => (49/50)*z) eq).trans (by ring))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(scores F ht j i).1,(scores F ht j i).2]
  unfold delta avg
  field_simp
  ring

#print axioms scoreMean
end Sprint


set_option autoImplicit false
set_option maxHeartbeats 1800000


open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

theorem project_sum {I : Type} [Fintype I] (u : Row T) (z : I → Fin T → ℝ) :
    project u (fun k => ∑ i, z i k) = ∑ i, project u (z i) := by
  simp only [project, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem observed_eq (y : Paper.Matrix n T) :
    observed (counts y) = fun k => ∑ i, signs (y i) k := by
  funext k
  have h := congrArg (fun a : ℤ => (a:ℝ)) (signSums_eq_countPos y k)
  unfold signSums at h
  simp only [Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    apply_ite (Int.cast : ℤ → ℝ),Int.cast_one, Int.cast_neg] at h
  simpa only [observed, counts_val, signs, sign] using h.symm

theorem form_sum {I : Type} [Fintype I] (j : Fin T) (z : I → Fin T → ℝ) (s : Fin T → ℝ) :
    form F j (fun k => ∑ i, z i k) s = ∑ i, form F j (z i) s := by
  simp only [form, project_sum, Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]

theorem form_symm (j : Fin T) (s t : Fin T → ℝ) : form F j s t = form F j t s := by
  simp only [form, mul_comm]

theorem observed_statistic (j : Fin T) (y : Paper.Matrix n T) :
    statistic F j (counts y) =
    ∑ i, ∑ l, form F j (signs (y i)) (signs (y l)) := by
  unfold statistic
  rw [observed_eq,form_sum F j (fun i => signs (y i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [form_symm,form_sum F j (fun i => signs (y i))]
  exact Finset.sum_congr rfl fun _ _ => form_symm _ _ _ _

def off (j : Fin T) (y : Paper.Matrix n T) :=
    ∑ i, ∑ l, if i=l then (0:ℝ) else form F j (signs (y i)) (signs (y l))

theorem decompose (j : Fin T) (y : Paper.Matrix n T) :
    statistic F j (counts y) = (∑ i, score F j (y i)) + off F j y := by
  rw [observed_statistic,off,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let h (l : Fin n) := form F j (signs (y i)) (signs (y l))
  have e (l : Fin n) : h l = (if i=l then h l else 0) + (if i=l then 0 else h l) := by
    split <;> simp
  exact (Finset.sum_congr (s₁:=Finset.univ) rfl (fun l _ => e l)).trans (by
    rw [Finset.sum_add_distrib,Fintype.sum_ite_eq];rfl)

#print axioms decompose
end Sprint
