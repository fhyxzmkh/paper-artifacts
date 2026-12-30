import Paper.GaussianClaims

set_option autoImplicit false
noncomputable section
namespace Preprint.Lattice
variable {α β : Type} {p f : α → ℝ} {g : β → ℝ} {a b c : ℝ}

theorem tensor (hp : HasSum p a) (hg : HasSum g b) :
    HasSum (fun x : α × β => p x.1 * g x.2) (a*b) :=
  hp.mul hg (summable_mul_of_summable_norm hp.summable.norm hg.summable.norm)

def iid (p : α → ℝ) {n : ℕ} (x : Fin n → α) := ∏ i, p (x i)
def total (f : α → ℝ) {n : ℕ} (x : Fin n → α) := ∑ i, f (x i)

theorem mass (hp : HasSum p a) (n : ℕ) :
    HasSum (iid p (n:=n)) (a^n) := by
  induction n with
  | zero =>
    classical
    convert hasSum_ite_eq (fun i : Fin 0 => i.elim0 : Fin 0 → α) (1 : ℝ) using 1
    · funext x
      simp [iid, Subsingleton.elim x (fun i => i.elim0)]
    · simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).hasSum_iff]
    convert tensor hp ih using 1
    · funext x
      simp [iid, Fin.consEquiv, Fin.prod_univ_succ]
    · ring

theorem oneMoment (hp : HasSum p a) (hf : HasSum (fun x => p x * f x) (a*c))
    (n : ℕ) (t : Fin n) :
    HasSum (fun x : Fin n → α => iid p x * f (x t)) (a^n*c) := by
  induction n with
  | zero => exact t.elim0
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).hasSum_iff]
    cases t using Fin.cases with
    | zero =>
      convert tensor hf (mass hp n) using 1
      · funext x
        simp [iid, Fin.consEquiv, Fin.prod_univ_succ]
        ring
      · ring
    | succ i =>
      convert tensor hp (ih i) using 1
      · funext x
        simp [iid, Fin.consEquiv, Fin.prod_univ_succ]
        ring
      · ring

theorem moments (hp : HasSum p 1) (h1 : HasSum (fun x => p x * f x) 0)
    (h2 : HasSum (fun x => p x * (f x)^2) b) (n : ℕ) :
    HasSum (fun x : Fin n → α => iid p x * total f x) 0 ∧
    HasSum (fun x : Fin n → α => iid p x * (total f x)^2) (n*b) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := mass hp n
    rw [one_pow] at h
    constructor
    · rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).hasSum_iff]
      convert (tensor h1 h).add (tensor hp ih.1) using 1
      · funext x
        simp [total, iid, Fin.consEquiv, Fin.sum_univ_succ, Fin.prod_univ_succ]
        ring
      · ring
    · rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).hasSum_iff]
      convert ((tensor h2 h).add ((tensor h1 ih.1).mul_left 2)).add (tensor hp ih.2) using 1
      · funext x
        simp [total, iid, Fin.consEquiv, Fin.sum_univ_succ, Fin.prod_univ_succ]
        ring
      · push_cast
        ring
end Preprint.Lattice
