import MeanDesign
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Spectral.Ridge
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable (w : Ω → ℝ) (V : Ω → ι → ℝ) (τ : ℝ)

def dot (x y : ι → ℝ) := ∑ i, x i * y i
def inner (f g : Ω → ℝ) := ∑ y, w y * (f y * g y)
def image (x : ι → ℝ) (y : Ω) := dot (V y) x

def normal : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := τ*x i + ∑ y, w y * (V y i * image V x y)
  map_add' x z := by
    funext i
    simp only [image,dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    have h (y : Ω) : image V (c • x) y = c*image V x y := by
      simp only [image,dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum]
    rw [mul_left_comm τ]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

lemma dual (x z : ι → ℝ) :
    dot (normal w V τ x) z = τ*dot x z + inner w (image V x) (image V z) := by
  change (∑ i, (τ*x i + ∑ y, w y * (V y i * image V x y))*z i) = _
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,dot,Finset.mul_sum,inner]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [image,dot]
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma inner_pos (hw : ∀ y, 0 ≤ w y) (f : Ω → ℝ) : 0 ≤ inner w f f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_self_nonneg _)

lemma dot_pos (x : ι → ℝ) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma bijective (hw : ∀ y, 0 ≤ w y) (ht : 0 < τ) :
    Function.Bijective (normal w V τ) := by
  suffices h : Function.Injective (normal w V τ) from ⟨h,LinearMap.surjective_of_injective h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have e := dual w V τ x x
  rw [hx,show dot 0 x = 0 from by simp [dot]] at e
  have hu : dot x x ≤ 0 := le_of_mul_le_mul_left
    (by rw [mul_zero]; linarith only [e,inner_pos w hw (image V x)]) ht
  funext i
  have hi : x i*x i ≤ dot x x :=
    Finset.single_le_sum (f:=fun i => x i * x i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  change x i = 0
  nlinarith

variable {w V τ}
structure FilterMap (w : Ω → ℝ) (V : Ω → ι → ℝ) (τ : ℝ) where
  C : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)
  eqn : ∀ x, normal w V τ (C x) = τ • x
  nonneg : ∀ y, 0 ≤ w y
  pos : 0 < τ

theorem exists_filter (V : Ω → ι → ℝ) (hw : ∀ y, 0 ≤ w y) (ht : 0 < τ) :
    Nonempty (FilterMap w V τ) := by
  let A := LinearEquiv.ofBijective _ (bijective w V τ hw ht)
  refine ⟨⟨τ • A.symm.toLinearMap,?_,hw,ht⟩⟩
  intro x
  change normal w V τ (τ • A.symm x) = _
  rw [map_smul]
  exact congrArg (fun r => τ • r) (A.apply_symm_apply x)

namespace FilterMap
variable (D : FilterMap w V τ)

lemma equation (x z : ι → ℝ) :
    inner w (image V (D.C x)) (image V z) = τ*(dot x z - dot (D.C x) z) := by
  have h := dual w V τ (D.C x) z
  rw [D.eqn,show dot (τ • x) z = τ*dot x z by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]] at h
  linarith

lemma basic (x : ι → ℝ) :
    dot (D.C x) (D.C x) ≤ dot x x ∧
    inner w (image V (D.C x)) (image V (D.C x)) ≤ τ*dot x x ∧
    τ * dot (x - D.C x) (x - D.C x) ≤ inner w (image V x) (image V x) := by
  let y := D.C x
  let u := image V x
  let v := image V y
  have h0 := D.pos
  have E : inner w v v = τ*(dot x y-dot y y) := D.equation x y
  have F : inner w v u = τ*(dot x x-dot y x) := D.equation x x
  have a : dot y y ≤ dot x y := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [E,inner_pos w D.nonneg v]
  have b : dot y x = dot x y := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e : dot (x-y) (x-y) = dot x x-dot x y-dot y x+dot y y := by
    simp only [dot,Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib];ring
  have h : dot x y ≤ dot x x := by linarith only [e,b,a,dot_pos (x-y)]
  refine ⟨a.trans h,?_,?_⟩
  · rw [D.equation]
    apply mul_le_mul_of_nonneg_left _ h0.le
    exact (sub_le_self _ (dot_pos y)).trans h
  have g : 0 ≤ inner w u u - 2*inner w v u + inner w v v := by
    unfold inner
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    linarith only [mul_nonneg (D.nonneg i) (sq_nonneg (u i-v i))]
  change τ * dot (x-y) (x-y) ≤ inner w u u
  rw [e]
  linarith only [E,F,g,mul_le_mul_of_nonneg_left h h0.le,congrArg (fun a => τ*a) b]

lemma symmetry (x z : ι → ℝ) : dot (D.C x) z = dot x (D.C z) := by
  have a := D.equation x (D.C z)
  have b := D.equation z (D.C x)
  have e : inner w (image V (D.C x)) (image V (D.C z)) =
      inner w (image V (D.C z)) (image V (D.C x)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have comm (f g : ι → ℝ) : dot f g = dot g f :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [comm z,comm (D.C z)] at b
  exact mul_left_cancel₀ D.pos.ne' (by linarith only [a,b,e] :
    τ * dot (D.C x) z = τ * dot x (D.C z))

def adj {ι Ω : Type} [Fintype Ω] {w : Ω → ℝ} {V : Ω → ι → ℝ} (f : Ω → ℝ) (i : ι) := ∑ y, w y * (f y * V y i)

lemma adj_eq (f : Ω → ℝ) (x : ι → ℝ) :
    dot (adj (V:=V) (w:=w) f) x = inner w f (image V x) := by
  simp only [dot,adj,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [image,dot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma filtered_test (f : Ω → ℝ) :
    dot (D.C (adj (V:=V) (w:=w) f)) (D.C (adj (V:=V) (w:=w) f)) ≤
      τ * inner w f f := by
  let a := adj (V:=V) (w:=w) f
  let x := D.C a
  let g := image V (D.C x)
  have he : dot x x = inner w f g := (D.symmetry a x).trans (adj_eq f (D.C x))
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (f:=fun i => w i * (f i * f i)) (g:=fun i => w i * (g i * g i))
    (r:=fun i => w i * (f i * g i))
    (fun i _ => mul_nonneg (D.nonneg i) (mul_self_nonneg _))
    (fun i _ => mul_nonneg (D.nonneg i) (mul_self_nonneg _))
    (fun _ _ => le_of_eq (by ring))
  change inner w f g ^ 2 ≤ inner w f f * inner w g g at hs
  rw [← he] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_left (D.basic x).2.1 (inner_pos w D.nonneg f))
  change dot x x ≤ τ * inner w f f
  rcases (dot_pos x).eq_or_lt with hz|hz
  · rw [← hz]; exact mul_nonneg D.pos.le (inner_pos w D.nonneg f)
  exact le_of_mul_le_mul_right (by linarith only [h]) hz

variable [DecidableEq ι]

def unit (i j : ι) : ℝ := if j=i then 1 else 0

lemma coefficient (f : Ω → ℝ) (i : ι) :
    inner w f (image V (D.C (unit i))) = D.C (adj (V:=V) (w:=w) f) i := by
  rw [← adj_eq,← D.symmetry]
  simp [dot,unit,mul_ite]

theorem total_movement :
    τ * (∑ i, dot (unit i-D.C (unit i)) (unit i-D.C (unit i))) ≤
      ∑ i, inner w (fun y => V y i) (fun y => V y i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : image V (unit i) = (fun y => V y i) := by
    funext y; simp [image,unit,dot,mul_ite]
  rw [← e]
  exact (D.basic (unit i)).2.2

theorem total_test {J : Type} [Fintype J] (f : J → Ω → ℝ) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∑ i, ∑ j, p j * (inner w (f j) (image V (D.C (unit i))))^2) ≤
      τ * ∑ j, p j * inner w (f j) (f j) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [← Finset.mul_sum,D.coefficient,sq]
  rw [mul_left_comm τ]
  exact mul_le_mul_of_nonneg_left (D.filtered_test (f j)) (hp j)

end FilterMap
#print axioms FilterMap.total_movement
#print axioms FilterMap.total_test
#print axioms exists_filter
#print axioms FilterMap.basic
end Spectral.Ridge
