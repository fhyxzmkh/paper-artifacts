import V8Math.BitContinuous

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

theorem flip_endpoints (f : Encoder) (x : ℝ) :
    f.flip.lower x = 1-f.upper x ∧ f.flip.upper x = 1-f.lower x := by
  have h (p : ℝ) : p ∈ Icc (f.flip.lower x) (f.flip.upper x) ↔
      1-p ∈ Icc (f.lower x) (f.upper x) := by
    rw [← f.half_interval,← f.flip.half_interval]
    exact f.flip_range x (1/2) p
  have a := ((h _).mp (left_mem_Icc.mpr (f.flip.ordered x))).2
  have b := ((h _).mp (right_mem_Icc.mpr (f.flip.ordered x))).1
  have c := ((h (1-f.upper x)).mpr (by rw [sub_sub_cancel];exact right_mem_Icc.mpr (f.ordered x))).1
  have d := ((h (1-f.lower x)).mpr (by rw [sub_sub_cancel];exact left_mem_Icc.mpr (f.ordered x))).2
  constructor <;> linarith

theorem rev_endpoints (f : Encoder) (x : ℝ) :
    f.rev.lower x = f.lower (-x) ∧ f.rev.upper x = f.upper (-x) := by
  have h (p : ℝ) : p ∈ Icc (f.rev.lower x) (f.rev.upper x) ↔
      p ∈ Icc (f.lower (-x)) (f.upper (-x)) := by
    rw [← f.half_interval,← f.rev.half_interval]
    exact f.rev_range x (1/2) p
  exact ⟨le_antisymm ((h _).mpr (left_mem_Icc.mpr (f.ordered _))).1
    ((h _).mp (left_mem_Icc.mpr (f.rev.ordered _))).1,
    le_antisymm ((h _).mp (right_mem_Icc.mpr (f.rev.ordered _))).2
    ((h _).mpr (right_mem_Icc.mpr (f.ordered _))).2⟩

def Apart (f : Encoder) (δ : ℝ) : Prop :=
  ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, δ ≤ y-x →
    ∀ p ∈ bitRange x (1/2) f.f, p ∉ bitRange y (1/2) f.f

def Rising (f : Encoder) (δ : ℝ) : Prop :=
  ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, δ ≤ y-x → f.upper x < f.lower y

variable {f : Encoder} {δ : ℝ}

theorem Apart.interval (h : f.Apart δ) {x y : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hg : δ ≤ y-x) :
    f.upper x < f.lower y ∨ f.upper y < f.lower x := by
  by_contra! he
  have hm := h x hx y hy hg (max (f.lower x) (f.lower y))
  rw [f.half_interval,f.half_interval] at hm
  exact hm ⟨le_max_left _ _,max_le (f.ordered x) he.1⟩
    ⟨le_max_right _ _,max_le he.2 (f.ordered y)⟩

theorem Apart.no_reverse (h : f.Apart δ) {x y a b : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hg : δ ≤ y-x)
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) (hk : δ ≤ b-a)
    (h₁ : f.upper x < f.lower y) (h₂ : f.upper b < f.lower a) : False := by
  let F (t : ℝ) := (1-t)*x+t*a
  let G (t : ℝ) := (1-t)*y+t*b
  let D (t : ℝ) := f.meanBit (F t)-f.meanBit (G t)
  have hc : Continuous D := (f.mean_lipschitz.continuous.comp (show Continuous F by
    unfold F;fun_prop)).sub (f.mean_lipschitz.continuous.comp (show Continuous G by unfold G;fun_prop))
  have hz : (0:ℝ) ∈ Icc (D 0) (D 1) := by
    simp only [D,F,G,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add,mem_Icc]
    constructor <;> linarith [(f.mean_mem x).2,(f.mean_mem y).1,(f.mean_mem a).1,(f.mean_mem b).2]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hz
  have hp := sub_nonneg.mpr ht.2
  have hq := ht.1
  have cv : Convex ℝ (Icc (-1:ℝ) 1) := convex_Icc _ _
  have hf : F t ∈ Icc (-1:ℝ) 1 := cv hx ha hp hq (by ring)
  have hh : G t ∈ Icc (-1:ℝ) 1 := cv hy hb hp hq (by ring)
  have hs : δ ≤ G t-F t := by
    unfold F G
    linarith [mul_le_mul_of_nonneg_left hg hp,mul_le_mul_of_nonneg_left hk hq]
  have hn := h _ hf _ hh hs (f.meanBit (F t))
  rw [f.half_interval,f.half_interval] at hn
  apply hn (f.mean_mem _)
  rw [show f.meanBit (F t) = f.meanBit (G t) from sub_eq_zero.mp he]
  exact f.mean_mem _

theorem Apart.orientation (h : f.Apart δ) (hd : δ ≤ 2) : f.Rising δ ∨ f.flip.Rising δ := by
  have ha : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hb : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hg : δ ≤ 1-(-1) := by linarith
  rcases h.interval ha hb hg with hh|hh
  · left
    intro x hx y hy hk
    exact (h.interval hx hy hk).resolve_right (h.no_reverse ha hb hg hx hy hk hh)
  · right
    intro x hx y hy hk
    have ht := (h.interval hx hy hk).resolve_left (fun h₁ => h.no_reverse hx hy hk ha hb hg h₁ hh)
    rw [(f.flip_endpoints x).2,(f.flip_endpoints y).1]
    linarith

end Encoder

end
end V8.RealModel
