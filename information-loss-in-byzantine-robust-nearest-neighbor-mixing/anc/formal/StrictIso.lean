import SpinSpread
import SpinValue
import SpinSpectrum
import SpinGap
import SpinGroups
import IsoRecover
open Matrix Finset
noncomputable section
namespace NNM

open Group4
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Shape3 (P : ℕ) := (Fin 2 ⊕ Fin P) ⊕ Fin P

theorem strict_iso (P : ℕ) (hp : 0 < P) (U' : Finset ι)
    (budget : 3*U'.card ≤ Fintype.card ι) (pf : 0 < U'.card) :
    let H := U'ᶜ
    let b : ℝ := 42/100
    let a := (U'.card:ℝ)*b/H.card
    ∃ (X : ℝ → ι → Sq (Shape3 P)) (S : ι → Finset ι),
      (∀ i, (S i).card = H.card ∧ U' ⊆ S i ∧ center (S i) (X 1) = center (S i) (X (-1))) ∧
      (∀ i j, (X 1 i)ᵀ * X 1 j = (X (-1) i)ᵀ * X (-1) j) ∧
      nuclear (center H (X 1)-center H (X (-1))) = 2*a*Real.sqrt P ∧
      (∀ s : ℝ, s=1 ∨ s= -1 → Function.Injective (X s) ∧
        (totalPair H (X s) ≤ 5*((H.card:ℝ)-1)*U'.card ∧ totalVar H (X s) ≤ 9*U'.card) ∧
        (∀ i, IsUnit (X s i) ∧ gramDiag (X s i) ∧ ∀ f : ℝ → ℝ,
          specSum (X s i) f = f (1/4)+f (1/10000)+
          P*f (((b-a)/Real.sqrt P)^2)+P*f ((a/Real.sqrt P)^2)) ∧
        (∀ i, ∀ j ∈ S i, ∀ k, k ∉ S i →
          Real.sqrt (energy (X s i-X s j))+3/1000 < Real.sqrt (energy (X s i-X s k))) ∧
        ∀ N : ι → Finset ι, (∀ i, (N i).card=H.card) →
          (∀ i, Closest (fun j k => nuclear (X s j-X s k)) i (N i)) →
          let Y := fun i => center (N i) (X s)
          ∀ Z, (∀ j, ∑ i, nuclear (Y i-Z) ≤ ∑ i, nuclear (Y i-Y j)) → Z=center H (X s)) ∧
      ∃ v L, pair_loss (center H (X 1)) (center H (X (-1))) v L ∧
        a*Real.sqrt P/(b*Real.sqrt P+51/100) ≤ L := by
  intro H b a
  have h : 2*U'.card ≤ H.card := by unfold H; rw [card_compl]; omega
  have ph : 0 < (H.card:ℝ) := by exact_mod_cast (show 0 < H.card by omega)
  have ha : 0 < a := by unfold a b; positivity
  have ub : 2*a ≤ 42/100 := by
    have e : (2:ℝ)*U'.card ≤ H.card := by exact_mod_cast h
    unfold a b
    field_simp
    linarith
  obtain ⟨g,mem,sz,small⟩ := split_groups U' budget
  obtain ⟨r,inj,cl,close⟩ := stable_spin g (a/100) (by positivity)
  let S (i : ι) := (univ.filter fun j => g j=excludes (g i))ᶜ
  let X := doubleX P U' (spinAt ∘ r) a b
  have size (i : ι) : (S i).card = H.card := by unfold S H; rw [card_compl,sz,card_compl]
  have inc (i : ι) : U' ⊆ S i := by
    intro j hj
    apply mem_compl.mpr
    intro z
    have e : g j = excludes (g i) := (mem_filter.mp z).2
    rw [(mem j).mp hj,excludes] at e
    split at e <;> contradiction
  refine ⟨X,S,?_,double_cross _ _ _ _ _,?_,?_,spin_value P hp U' H
    (fun _ h => mem_compl.mp h) ph r a ha ub⟩
  · intro i
    refine ⟨size i,inc i,double_cancel _ _ _ _ _ _ (inc i) ?_⟩
    rw [size]
    unfold a
    field_simp
  · have hd : ∀ i ∈ H, i ∉ U' := fun _ h => mem_compl.mp h
    unfold X
    rw [double_mean _ _ _ _ _ _ _ hd ph,double_mean _ _ _ _ _ _ _ hd ph,
      twin_nuclear _ hp,sub_self,nuc_zero,sub_self,abs_zero,one_mul,neg_one_mul,
      abs_of_pos (show 0 < a - -a by linarith)]
    ring
  intro s hs
  have sq : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
  refine ⟨double_inj _ _ _ inj _ _ _,?_,?_,?_,?_⟩
  · have hh : 1 < (H.card:ℝ) := by exact_mod_cast (show 1 < H.card by omega)
    exact spin_spread P hp U' H (fun _ h => mem_compl.mp h) hh g r a s small ha
      (by linarith) (by unfold a b; field_simp) close
  · intro i
    have l := full_spin P hp U' r a b s ha (by unfold b; linarith) sq i
    exact ⟨(l id).1,(l id).2.1,fun f => (l f).2.2⟩
  · intro i j hj k hk
    simp only [S,mem_compl,mem_filter,mem_univ,true_and,not_not] at hj hk
    exact spin_gap P hp U' g mem r cl a s ha ub sq i j k hj hk
  intro N ns near
  exact (nuclear_recover (X s) U' N (by change U'.card < H.card; omega) ns near
    (fun i j k hi hj hk => by
      obtain ⟨l,r⟩ := spin_sep P hp U' g mem r cl a s hs i j k hi hj hk
      exact l.trans_lt r)).2
end NNM
