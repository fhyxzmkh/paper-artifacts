import BitCore
import Mathlib.Data.Nat.Log
noncomputable section
open scoped Classical
namespace Certificate
variable {I A : Type} [Fintype I] [AddCommGroup A]
variable {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)]


theorem finite_legal (n : ℕ) : Set.Finite {x : Hist I | Legal n x} := by
  apply (Set.finite_range (fun y : I → Fin (n+1) => (fun i => ((y i).val:ℤ)))).subset
  intro x hx
  have hu (i : I) : x i ≤ (n:ℤ) := by
    have h : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (f := x) (fun j _ => hx.2 j) (Finset.mem_univ i)
    exact h.trans_eq hx.1
  refine ⟨fun i => ⟨(x i).toNat, by have := hu i; omega⟩, ?_⟩
  exact funext fun i => Int.toNat_of_nonneg (hx.2 i)

def types (I : Type) [Fintype I] (n : ℕ) : Finset (Hist I) :=
  (finite_legal n).toFinset

theorem mem_types (n : ℕ) (x : Hist I) : x ∈ types I n ↔ Legal n x := by
  simp [types]

def values (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) (n : ℕ) (a : A) : Finset (Γ n) :=
  ((types I n).filter fun x => F x = a).image (S n)

def states (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) (n : ℕ) : ℕ :=
  (types I n).sup fun x => (values F S n (F x)).card

def bits (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) (n : ℕ) : ℕ :=
  Nat.clog 2 (states F S n)


theorem values_le (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) (n : ℕ) (a : A) :
    (values F S n a).card ≤ states F S n := by
  by_cases h : (values F S n a).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨x,hx,_⟩ := Finset.mem_image.mp hv
    obtain ⟨hx',rfl⟩ := Finset.mem_filter.mp hx
    exact Finset.le_sup (f := fun y => (values F S n (F y)).card) hx'
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

theorem fits_bits (F : Hist I →+ A) (S : ∀ n, Hist I →+ Γ n) :
    Fits F S (bits F S) := by
  have le (n : ℕ) (a : A) : (values F S n a).card ≤ 2 ^ bits F S n :=
    (values_le F S n a).trans (Nat.le_pow_clog (by decide) _)
  let code := fun (n : ℕ) (a : A) (v : Γ n) =>
    if h : v ∈ values F S n a then
      Fin.castLE (le n a) ((values F S n a).equivFin ⟨v,h⟩)
    else (⟨0,by positivity⟩ : Fin (2 ^ bits F S n))
  refine ⟨fun n x => code n (F x) (S n x), ?_⟩
  intro n x y hx hy hf he
  have h₁ : S n x ∈ values F S n (F y) :=
    Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(mem_types n x).mpr hx,hf⟩,rfl⟩
  have h₂ : S n y ∈ values F S n (F y) :=
    Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨(mem_types n y).mpr hy,rfl⟩,rfl⟩
  change code n (F x) (S n x) = code n (F y) (S n y) at he
  rw [hf] at he
  simp only [code,dite_eq_left h₁,dite_eq_left h₂] at he
  exact congrArg Subtype.val ((values F S n (F y)).equivFin.injective
    (Fin.castLE_injective (le n (F y)) he))

end Certificate