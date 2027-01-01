import RankSaving
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {X J : Type}

/-- If every tilt of g by f takes a strictly positive value, then
one can achieve g > 0 on the slice f = 0 using a rational mixture. -/
theorem slice {P : X → Prop} {f : X → ℚ} {g : X → ℝ}
    (blend : ∀ x y, P x → P y → ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
      ∃ z, P z ∧ f z = q * f x + (1-q)*f y ∧
        g z = (q:ℝ) * g x + (1-q)*g y)
    (plus : ∃ x, P x ∧ 0 < f x)
    (minus : ∃ x, P x ∧ f x < 0)
    (tilt : ∀ a : ℝ, ∃ x, P x ∧ 0 < g x + a * f x) :
    ∃ x, P x ∧ f x = 0 ∧ 0 < g x := by
  by_contra! h
  let T : Set ℝ := {a | ∃ x, P x ∧ 0 < f x ∧ a = g x / f x}
  obtain ⟨w,hw,hw'⟩ := plus
  have hn : T.Nonempty := ⟨_,w,hw,hw',rfl⟩
  have bound (y : X) (hy : P y) (hy' : f y < 0) : g y / (f y:ℝ) ∈ upperBounds T := by
    rintro _ ⟨x,hx,hx',rfl⟩
    let q := -f y / (f x - f y)
    have hp := sub_pos.mpr (hy'.trans hx')
    have hq : 0 ≤ q := div_nonneg (by linarith) hp.le
    have hq' : q ≤ 1 := by unfold q; rw [div_le_iff₀ hp];linarith
    obtain ⟨z,hz,hf,hg⟩ := blend x y hx hy q hq hq'
    have hz' : f z = 0 := by rw [hf]; unfold q; field_simp;ring
    have hzy := h z hz hz'
    rw [hg] at hzy
    have hx0 : 0 < (f x:ℝ) := by exact_mod_cast hx'
    have hy0 : (f y:ℝ) < 0 := by exact_mod_cast hy'
    unfold q at hzy
    push_cast at hzy
    have hxy := sub_pos.mpr (hy0.trans hx0)
    field_simp at hzy
    rw [div_le_iff₀ hx0,div_mul_eq_mul_div,le_div_iff_of_neg hy0]
    linarith
  obtain ⟨v,hv,hv'⟩ := minus
  have hb : BddAbove T := ⟨_,bound v hv hv'⟩
  obtain ⟨x,hx,hg⟩ := tilt (-sSup T)
  rcases lt_trichotomy (f x) 0 with hh|hh|hh
  · have h1 := csSup_le hn (bound x hx hh)
    rw [le_div_iff_of_neg (by exact_mod_cast hh : (f x:ℝ) < 0)] at h1
    linarith
  · rw [hh,Rat.cast_zero,mul_zero,add_zero] at hg
    exact hg.not_ge (h x hx hh)
  · have h1 := le_csSup hb (show g x / (f x:ℝ) ∈ T from ⟨x,hx,hh,rfl⟩)
    rw [div_le_iff₀ (by exact_mod_cast hh : 0 < (f x:ℝ))] at h1
    linarith

theorem rational_slice (F : X → J → ℚ) (s : Finset J)
    (P : X → Prop) (hp : ∃ x, P x)
    (hb : ∀ x y, P x → P y → ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
      ∃ z, P z ∧ ∀ j, F z j = q * F x j + (1-q)*F y j)
    (hg : ∀ v : J → ℝ, (∃ j ∈ s, v j ≠ 0) →
      ∃ x, P x ∧ 0 < ∑ j ∈ s, v j * F x j) :
    ∃ z, P z ∧ ∀ j ∈ s, F z j = 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty => simpa
  | @insert i s hi ih =>
    have test (a : ℝ) (ha : a ≠ 0) : ∃ x, P x ∧ 0 < a * F x i := by
      obtain ⟨x,hx,hh⟩ := hg (Pi.single i a) ⟨i,mem_insert_self _ _,by simpa⟩
      refine ⟨x,hx,?_⟩
      simpa [Pi.single_apply,ite_mul] using hh
    have plus : ∃ x, P x ∧ 0 < F x i := by simpa using test 1 one_ne_zero
    have minus : ∃ x, P x ∧ F x i < 0 := by simpa using test (-1) (by norm_num)
    let Q := fun x => P x ∧ F x i = 0
    have hn : ∃ x, Q x := by
      obtain ⟨x,hx,hx'⟩ := plus
      obtain ⟨y,hy,hy'⟩ := minus
      have h0 := sub_pos.mpr (hy'.trans hx')
      obtain ⟨z,hz,he⟩ := hb x y hx hy (-F y i / (F x i-F y i))
        (div_nonneg (by linarith) h0.le) (by rw [div_le_iff₀ h0];linarith)
      refine ⟨z,hz,?_⟩
      rw [he];field_simp;ring
    have hc : ∀ x y, Q x → Q y → ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
        ∃ z, Q z ∧ ∀ j, F z j = q * F x j + (1-q)*F y j := by
      intro x y hx hy q hq hq'
      obtain ⟨z,hz,he⟩ := hb x y hx.1 hy.1 q hq hq'
      exact ⟨z,⟨hz,by rw [he,hx.2,hy.2];ring⟩,he⟩
    suffices hh : ∀ v : J → ℝ, (∃ j ∈ s, v j ≠ 0) →
        ∃ x, Q x ∧ 0 < ∑ j ∈ s, v j * F x j by
      obtain ⟨z,hz,hs⟩ := ih Q hn hc hh
      exact ⟨z,hz.1,by simpa [hz.2] using hs⟩
    rintro v ⟨j,hj,hv⟩
    let g (x : X) := ∑ j ∈ s, v j * F x j
    have ht (a : ℝ) : ∃ x, P x ∧ 0 < g x + a * F x i := by
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨x,hx,h⟩ := hg (Function.update v i a)
        ⟨j,mem_insert_of_mem hj,by rwa [Function.update_of_ne hji]⟩
      rw [sum_insert hi,Function.update_self,add_comm] at h
      have h1 : ∑ l ∈ s, Function.update v i a l * (F x l:ℝ) = g x := by
        apply sum_congr rfl;intro l hl
        rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
      exact ⟨x,hx,by rwa [h1] at h⟩
    obtain ⟨x,hx,h0,hh⟩ := slice (P := P) (f := fun x => F x i) (g := g) (by
      intro x y hx hy q hq hq'
      obtain ⟨z,hz,he⟩ := hb x y hx hy q hq hq'
      refine ⟨z,hz,he i,?_⟩
      unfold g
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl;intro l _
      rw [he];push_cast;ring) plus minus ht
    exact ⟨x,⟨hx,h0⟩,hh⟩

#print axioms rational_slice
end Wd
end Certificate