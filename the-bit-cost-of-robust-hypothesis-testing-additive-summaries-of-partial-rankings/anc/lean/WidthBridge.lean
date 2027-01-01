import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
variable {m n : ℕ}


abbrev Bridge (m : ℕ) := ↥(powersetCard m (univ : Finset (Fin (2*m))))

theorem bridge_card (m : ℕ) : Fintype.card (Bridge m) = (2*m).choose m := by
  simp [Bridge]

instance (m : ℕ) : Nonempty (Bridge m) :=
  Fintype.card_pos_iff.mp (by rw [bridge_card];exact Nat.choose_pos (by omega))

def nup (s : Finset (Fin n)) (r : ℕ) := (s.filter fun i => i.val < r).card
def peak (s : Finset (Fin n)) :=
  (range (n+1)).sup (fun r => 2*nup s r - r)

theorem nup_step (s : Finset (Fin n)) (r : ℕ) (hr : r < n) :
    nup s (r+1) ≤ nup s r + 1 := by
  apply le_trans _ (card_insert_le (⟨r,hr⟩ : Fin n) (s.filter fun i => i.val < r))
  apply card_le_card
  intro i hi
  obtain ⟨hs,hv⟩ := mem_filter.mp hi
  by_cases h : i.val = r
  · exact mem_insert.mpr (.inl (Fin.ext h))
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hs,by omega⟩))

theorem nup_full (r : ℕ) (hr : r ≤ n) :
    nup (univ : Finset (Fin n)) r = r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [nup]
  · have he : (univ.filter fun i : Fin n => i.val < r) = Iio (⟨r,h⟩ : Fin n) := by
      ext i; simp [Fin.lt_def]
    rw [nup,he,Fin.card_Iio]

theorem hitting (s : Finset (Fin n)) (h : ℕ) (hp : h < peak s) :
    ∃ r : ℕ, r ≤ n ∧ 2*nup s r = r+(h+1) ∧ ∀ p < r, 2*nup s p ≤ p+h := by
  have hx : ∃ r : ℕ, r ≤ n ∧ r+h < 2*nup s r := by
    by_contra! hbad
    apply hp.not_ge
    apply Finset.sup_le
    intro r hr
    have := hbad r (by simpa using hr)
    omega
  let r := Nat.find hx
  have hr : r ≤ n ∧ r+h < 2*nup s r := Nat.find_spec hx
  have hm (p) (hpr : p < r) : 2*nup s p ≤ p+h := by
    by_contra! hbad
    exact Nat.find_min hx hpr ⟨by omega,hbad⟩
  refine ⟨r,hr.1,?_,hm⟩
  cases e : r with
  | zero =>
    rw [e] at hr
    simp [nup] at hr
  | succ p =>
    have hh := hm p (by omega)
    have ht := nup_step s p (by omega)
    rw [e] at hr
    omega

def afterHit (s : Finset (Fin n)) (r : ℕ) :=
  univ.filter fun i => if i.val < r then i ∈ s else i ∉ s

theorem pre_hit (s : Finset (Fin n)) {p r : ℕ} (h : p ≤ r) :
    nup (afterHit s r) p = nup s p := by
  unfold nup
  congr 1
  ext i
  by_cases hi : i.val < p
  · simp [afterHit,hi,hi.trans_le h]
  · simp [hi]


theorem after_count (s : Finset (Fin n)) {r : ℕ} (hr : r ≤ n) :
    (afterHit s r).card + r + s.card = n + 2*nup s r := by
  let q := fun i : Fin n => i.val < r
  have h := card_filter_add_card_filter_not (s := s) q
  have h' := card_filter_add_card_filter_not (s := afterHit s r) q
  have h1 : ((afterHit s r).filter q).card = nup s r := pre_hit s le_rfl
  have h2 : ((afterHit s r).filter fun i => ¬ q i) =
      (univ.filter fun i => ¬ q i) \ (s.filter fun i => ¬ q i) := by
    ext i
    by_cases e : q i <;> simp [afterHit,← show q i = (i.val < r) from rfl,e]
  have h3 := card_filter_add_card_filter_not (s := univ) q
  have h4 : (univ.filter q).card = r := nup_full r hr
  rw [h1,h2,card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))] at h'
  rw [h4,card_fin] at h3
  change nup s r + _ = _ at h
  have hs := card_le_card (filter_subset_filter (fun i => ¬ q i) (subset_univ s))
  omega

theorem flip_after_twice (s : Finset (Fin n)) (r : ℕ) :
    afterHit (afterHit s r) r = s := by
  ext i;by_cases h : i.val < r <;> simp [afterHit,h]

abbrev Exc (m : ℕ) := Σ s : Bridge m, Fin (peak s.val)

def hitAt (u : Exc m) := (hitting u.1.val u.2.val u.2.isLt).choose
def reflectPath (u : Exc m) := afterHit u.1.val (hitAt u)

theorem reflected_card (u : Exc m) : (reflectPath u).card = m + (u.2.val+1) := by
  have h := (hitting u.1.val u.2.val u.2.isLt).choose_spec
  have hs := (mem_powersetCard.mp u.1.property).2
  unfold reflectPath hitAt
  have hh := after_count u.1.val h.1
  omega

theorem reflect_inj : Function.Injective (reflectPath (m := m)) := by
  have hmin (u v : Exc m) (h : reflectPath u = reflectPath v) : hitAt v ≤ hitAt u := by
    have he := congrArg card h
    rw [reflected_card,reflected_card] at he
    have hu := (hitting u.1.val u.2.val u.2.isLt).choose_spec.2.1
    have hv := (hitting v.1.val v.2.val v.2.isLt).choose_spec.2.2
    by_contra! hlt
    have ht : nup u.1.val (hitAt u) = nup v.1.val (hitAt u) := by
      calc
        _ = nup (reflectPath u) (hitAt u) := (pre_hit _ le_rfl).symm
        _ = _ := by rw [h]; exact pre_hit _ hlt.le
    have hw := hv _ hlt
    unfold hitAt at *
    omega
  intro u v h
  have hc := congrArg card h
  rw [reflected_card,reflected_card] at hc
  have ht := le_antisymm (hmin v u h.symm) (hmin u v h)
  have he := congrArg (fun s => afterHit s (hitAt v)) h
  simp only [reflectPath,ht,flip_after_twice] at he
  obtain ⟨s,i⟩ := u
  obtain ⟨t,j⟩ := v
  have hs : s = t := Subtype.ext he
  subst t
  have hi : i = j := Fin.ext (Nat.add_right_cancel (Nat.add_left_cancel hc))
  subst j;rfl


theorem peak_sum (m : ℕ) : 2 * ∑ s : Bridge m, peak s.val ≤ 2^(2*m) := by
  let f := fun p : Bool × Exc m => if p.1 then reflectPath p.2 else (reflectPath p.2)ᶜ
  have hne (u v : Exc m) : reflectPath u ≠ (reflectPath v)ᶜ := by
    intro h
    have he := congrArg card h
    rw [reflected_card,card_compl,reflected_card,Fintype.card_fin] at he
    omega
  have hi : Function.Injective f := by
    rintro ⟨b,u⟩ ⟨c,v⟩ h
    cases b <;> cases c <;> simp [f] at h ⊢
    · exact reflect_inj h
    · exact hne v u h.symm
    · exact hne u v h
    · exact reflect_inj h
  simpa only [Exc,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,
    Fintype.card_fin,Fintype.card_finset] using Fintype.card_le_of_injective f hi

def widthConst := Real.sqrt (Real.pi/2)

theorem bridge_mean (m : ℕ) :
    (𝔼 s : Bridge m, (2:ℝ) * peak s.val) ≤ widthConst * Real.sqrt (2*m+1) := by
  have hw := Real.Wallis.W_le m
  have hf : ((2*m).choose m:ℝ) * (m.factorial:ℝ) * m.factorial = (2*m).factorial := by
    exact_mod_cast (show (2*m).choose m * m.factorial * m.factorial = (2*m).factorial by
      simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial m m)
  have hpos := Nat.factorial_pos (2*m)
  have hm := Nat.factorial_pos m
  rw [Real.Wallis.W_eq_factorial_ratio,div_le_iff₀ (by positivity),← hf] at hw
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),← mul_sum,bridge_card]
  have h : 2 * (∑ s : Bridge m, (peak s.val:ℝ)) ≤ (2:ℝ)^(2*m) := by exact_mod_cast peak_sum m
  apply h.trans
  unfold widthConst
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,show 2*m*2 = 4*m by omega,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(m.factorial:ℝ)^4)
  linarith only [hw]

#print axioms bridge_mean

end Certificate