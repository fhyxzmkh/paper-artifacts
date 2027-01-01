import SavingCap
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {V : Type}

def alt (i j o : V) (F : Equiv.Perm V → ℝ) : ℝ :=
  let a := Equiv.swap i j
  let b := Equiv.swap j o
  F (Equiv.refl V) + F (a.trans b) + F (b.trans a) - F a - F b - F (Equiv.swap i o)

theorem alt_one {i j o : V} (h : i ≠ j) (hi : i ≠ o) (hj : j ≠ o)
    (F : V → ℝ) (v : V) : alt i j o (fun g => F (g v)) = 0 := by
  have h1 := Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm
  have h2 := Equiv.swap_apply_of_ne_of_ne h hi
  have h3 := Equiv.swap_apply_of_ne_of_ne h.symm hj
  by_cases hv : v = i
  · subst v;simp [alt,h2]
  by_cases hw : v = j
  · subst v;simp [alt,h1,h2,h3];ring
  by_cases ht : v = o
  · subst v;simp [alt,h1];ring
  simp [alt,Equiv.swap_apply_of_ne_of_ne hv hw,Equiv.swap_apply_of_ne_of_ne hw ht,
    Equiv.swap_apply_of_ne_of_ne hv ht]

theorem alt_fixed {i j o v : V} (h : i ≠ j) (hi : i ≠ o) (hj : j ≠ o)
    (hv : v ≠ i) (hv' : v ≠ j) (hv'' : v ≠ o) (F : V → V → ℝ) (w : V) :
    alt i j o (fun g => F (g v) (g w)) = 0 := by
  have hh := alt_one h hi hj (F v) w
  simpa only [alt,Equiv.trans_apply,Equiv.refl_apply,Equiv.swap_apply_of_ne_of_ne hv hv',
    Equiv.swap_apply_of_ne_of_ne hv' hv'',Equiv.swap_apply_of_ne_of_ne hv hv''] using hh

theorem alt_both {i j o : V} (h : i ≠ j) (hi : i ≠ o) (hj : j ≠ o)
    (F : V → V → ℝ) (ha : ∀ a b, F a b = - F b a)
    (hb : ∀ a b, a ≠ b → F a b = 1 ∨ F a b = -1) :
    alt i j o (fun g => F (g i) (g j)) ≠ 0 := by
  have h1 := Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm
  have h2 := Equiv.swap_apply_of_ne_of_ne h hi
  have h3 := Equiv.swap_apply_of_ne_of_ne h.symm hj
  simp [alt,h1,h2,h3]
  rcases hb i j h with h|h <;> rcases hb j o hj with h'|h' <;>
    rcases hb i o hi with h''|h'' <;> linarith [ha i j,ha j o,ha i o]

def altVec {I : Type} (i j o : V) (b : Equiv.Perm V → I) : Vec I :=
  let a := Equiv.swap i j
  let c := Equiv.swap j o
  let z (g : Equiv.Perm V) := (Pi.single (b g) 1 : Vec I)
  z (Equiv.refl V) + z (a.trans c) + z (c.trans a) - z a - z c - z (Equiv.swap i o)

omit [Fintype E] in
theorem alt_map {I : Type} (i j o : V) (b : Equiv.Perm V → I)
    (G : Vec I →ₗ[ℝ] Vec E) (e : E) :
    G (altVec i j o b) e = alt i j o (fun g => G (Pi.single (b g) 1) e) := by
  simp only [altVec,alt,map_sub,map_add,Pi.sub_apply,Pi.add_apply]

theorem alt_const {i j o : V} (c : ℝ) : alt i j o (fun _ => c) = 0 := by
  unfold alt
  ring

#print axioms alt_both
end Wd
end Certificate