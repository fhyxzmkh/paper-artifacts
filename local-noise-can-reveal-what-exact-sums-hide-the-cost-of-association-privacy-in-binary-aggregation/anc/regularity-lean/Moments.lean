import Variance
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (j : Fin T) (Q : Channel T) (x : Paper.Matrix n T)

def K (u v : Row T) := form F j (signs u) (signs v)
theorem Ksym (u v : Row T) : K F j u v = K F j v u := form_symm _ _ _ _

def mx (l : Fin n) (z : Row T) := ∑ w, Q.weight (x l) w * K F j z w
def cm (i l : Fin n) := ∑ z, Q.weight (x i) z * mx F j Q x l z

lemma cm_sym (i l : Fin n) : cm F j Q x i l = cm F j Q x l i := by
  simp only [cm,mx,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Ksym F j v u];ring

def rect (i l : Fin n) (z w : Row T) :=
  K F j z w - mx F j Q x l z - mx F j Q x i w + cm F j Q x i l

def lin (i : Fin n) (z : Row T) :=
  ∑ l, if i=l then K F j z z else 2 * mx F j Q x l z
def centerLin (i : Fin n) (z : Row T) :=
  lin F j Q x i z - ∑ w, Q.weight (x i) w * lin F j Q x i w

def arr (i l : Fin n) (y : Paper.Matrix n T) :=
  if i=l then centerLin F j Q x i (y i) else rect F j Q x i l (y i) (y l)

lemma rect_center (i l : Fin n) (w : Row T) :
    ∑ z, Q.weight (x i) z * rect F j Q x i l z w = 0 := by
  have e : ∑ z, Q.weight (x i) z * K F j z w = mx F j Q x i w := by
    unfold mx
    exact Finset.sum_congr rfl fun z _ => by rw [Ksym F j z w]
  simp only [rect,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,Q.mass,one_mul,e]
  unfold cm; ring

theorem arr_law : ArrayLaw Q x (arr F j Q x) where
  symm := by
    intro i l
    by_cases h : i=l
    · rw [h]
    funext y
    simp only [arr,ite_eq_right h,ite_eq_right (Ne.symm h),rect]
    rw [Ksym F j (y i) (y l),cm_sym F j Q x i l];ring
  ctr := by
    intro i l y
    by_cases h : i=l
    · simp only [arr,h,ite_true,Function.update_self,centerLin,mul_sub,Finset.sum_sub_distrib,
        ← Finset.sum_mul,Q.mass,one_mul,sub_self]
    simp only [arr,ite_eq_right h,Function.update_self,Function.update_of_ne (Ne.symm h)]
    exact rect_center F j Q x i l (y l)
  dep := by
    intro i k m hk hm y z
    simp only [arr,Function.update_of_ne hk.symm,Function.update_of_ne hm.symm]

def shift (i l : Fin n) (z : Row T) :=
  if i=l then K F j z z / 2 else mx F j Q x l z

def det : ℝ := (∑ i, ∑ z, Q.weight (x i) z * lin F j Q x i z) -
  ∑ i, ∑ l, if i=l then 0 else cm F j Q x i l

theorem arr_sum (y : Paper.Matrix n T) :
    total (arr F j Q x) y + det F j Q x = statistic F j (counts y) := by
  let s (i l : Fin n) := shift F j Q x i l (y i)
  let c (i l : Fin n) := if i=l then 0 else cm F j Q x i l
  have e (i l : Fin n) : arr F j Q x i l y =
      (if i=l then centerLin F j Q x i (y i) else 0) +
      K F j (y i) (y l) - s i l - s l i + c i l := by
    by_cases h : i=l
    · simp [h,arr,s,c,shift];ring
    · simp [h,(Ne.symm h),arr,s,c,shift,rect]
  have g (i : Fin n) : lin F j Q x i (y i) = 2 * (∑ l, s i l) := by
    rw [lin,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold s shift
    split <;> ring
  have r : (∑ i, ∑ l, s l i) = ∑ i, ∑ l, s i l := Finset.sum_comm
  rw [observed_statistic]
  change _ = ∑ i, ∑ l, K F j (y i) (y l)
  unfold total
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,Fintype.sum_ite_eq,centerLin,g]
  rw [r,← Finset.mul_sum]
  unfold det c
  ring

theorem arr_residual (y : Paper.Matrix n T) :
    statistic F j (counts y) - expect Q x (statistic F j) = total (arr F j Q x) y := by
  have mean : expect Q x (statistic F j) = det F j Q x := by
    rw [expect_eq_sum_outputWeight]
    change E Q x (fun w => statistic F j (counts w)) = _
    simp_rw [← arr_sum F j Q x]
    rw [E_add,centered_total (arr_law F j Q x),E_const,zero_add]
  rw [mean,← arr_sum F j Q x,add_sub_cancel_right]

theorem quadratic_variance :
    expect Q x (fun k => (statistic F j k - expect Q x (statistic F j))^2) =
    ∑ i, ∑ l, if i=l then ∑ z, Q.weight (x i) z * centerLin F j Q x i z ^ 2
      else 2 * ∑ z, Q.weight (x i) z * ∑ w, Q.weight (x l) w * rect F j Q x i l z w ^ 2 := by
  rw [expect_eq_sum_outputWeight]
  simp_rw [arr_residual F j Q x]
  change E Q x (fun y => total (arr F j Q x) y ^ 2) = _
  rw [variance_identity (arr_law F j Q x)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases h : i=l
  · simp only [h,arr,ite_true,add_zero]
    exact E_one Q x l (fun z => centerLin F j Q x l z ^ 2)
  simp only [arr,ite_eq_right h,← two_mul]
  rw [E_two Q x h (fun z w => rect F j Q x i l z w ^ 2)]

#print axioms quadratic_variance
end Sprint
