import Coin
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Paper Paper.ScalarRisk
namespace Comparison
variable {Ω : Type} [Fintype Ω] {b z : Ω → ℝ} {m : ℝ} {n : ℕ}

def iid (p : Ω → ℝ) (x : Fin n → Ω) : ℝ := ∏ i, p (x i)

lemma split_iid (p : Ω → ℝ) (f : (Fin (n+1) → Ω) → ℝ) :
    ∑ y, iid p y * f y = ∑ u, p u * ∑ v : Fin n → Ω, iid p v * f (Fin.cons u v) := by
  let e : Ω × (Fin n → Ω) ≃ (Fin (n+1) → Ω) := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
  rw [← Fintype.sum_equiv e (fun t => iid p (e t) * f (e t)) _ (fun _ => rfl),
      Fintype.sum_prod_type]
  simp only [e,Fin.consEquiv_apply,iid,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Finset.mul_sum,mul_assoc]

lemma swap_sum {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (p : J → ℝ) (f : I → J → ℝ) :
    (∑ i, w i * ∑ j, p j * f i j) = ∑ j, p j * ∑ i, w i * f i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem coins (h : Envelope b z m) (d : (Fin n → Ω) → ℝ) :
    ∃ f : Bits n → ℝ, ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
     ∑ t, signSampleMass n (m*θ) t * (f t - θ)^2 ≤
     ∑ y, iid (law b z θ) y * (d y - θ)^2 := by
  induction n with
  | zero =>
    refine ⟨fun _ => d Fin.elim0, fun θ _ => ?_⟩
    have e (x : Fin 0 → Ω) : d x = d Fin.elim0 := congrArg d (Subsingleton.elim _ _)
    simp [signSampleMass,bitWeight,iid,e]
  | succ n ih =>
    choose g hg using fun x : Ω => ih (fun y => d (Fin.cons x y))
    choose k hk using fun v : Bits n => coin h (fun x => g x v)
    refine ⟨fun t => k (Fin.tail t) (t 0),?_⟩
    intro θ ht
    let p := transition (m*θ) true
    change (∑ t : Bits (n+1), iid p t * (k (Fin.tail t) (t 0) - θ)^2) ≤ _
    rw [split_iid p (fun t : Bits (n+1) => (k (Fin.tail t) (t 0) - θ)^2),
        split_iid (law b z θ) (fun y => (d y - θ)^2)]
    simp only [Fin.tail_cons,Fin.cons_zero]
    rw [swap_sum p (iid p) (fun i v => (k v i - θ)^2)]
    refine (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hk v θ ht)
      (signSampleMass_nonneg n (coin_ok h ht) v)).trans ?_
    rw [swap_sum (signSampleMass n (m*θ)) (law b z θ) (fun v x => (g x v - θ)^2)]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x θ ht) (h.nonneg θ ht x)

#print axioms coins
end Comparison
end
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Paper Paper.ScalarRisk
namespace Comparison
variable {n : ℕ}

def fiber (k : Fin (n+1)) := Finset.univ.filter (fun t : Bits n => bitCount t = k)
def fiberMean (f : Bits n → ℝ) (k : Fin (n+1)) :=
    (∑ t ∈ fiber k, f t) / (fiber k).card

lemma mean_orth (f : Bits n → ℝ) (k : Fin (n+1)) :
    ∑ t ∈ fiber k, (f t - fiberMean f k) = 0 := by
  have h : (0:ℝ) < (fiber k).card := by
    exact_mod_cast Finset.card_pos.mpr (show (fiber k).Nonempty from
      ⟨representative k,by simp [fiber]⟩)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,fiberMean,
    mul_div_cancel₀ _ h.ne',sub_self]

lemma sample_eq (a : ℝ) {x y : Bits n} (h : bitCount x = bitCount y) :
    signSampleMass n a x = signSampleMass n a y := by
  obtain ⟨e,he⟩ := exists_perm_of_count_true_eq x y (congrArg Fin.val h)
  unfold signSampleMass bitWeight
  exact Fintype.prod_equiv e _ _ (fun i => by simp only [he])

lemma zero_cross (a θ : ℝ) (f : Bits n → ℝ) :
    (∑ t, 2*(fiberMean f (bitCount t)-θ)*signSampleMass n a t *
      (f t - fiberMean f (bitCount t))) = 0 := by
  let g (t : Bits n) := 2*(fiberMean f (bitCount t)-θ)*signSampleMass n a t *
      (f t - fiberMean f (bitCount t))
  have h (k : Fin (n+1)) : ∑ t ∈ fiber k, g t = 0 := by
    calc
      _ = 2*(fiberMean f k-θ)*signSampleMass n a (representative k) *
          ∑ t ∈ fiber k, (f t - fiberMean f k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have e : bitCount t = k := (Finset.mem_filter.mp ht).2
        unfold g
        rw [e,sample_eq a (e.trans (bitCount_representative k).symm)]
      _ = 0 := by rw [mean_orth,mul_zero]
  have m : (∑ k, ∑ t ∈ fiber k, g t) = 0 := Finset.sum_eq_zero fun k _ => h k
  unfold fiber at m
  simp only [Finset.sum_filter] at m
  rw [Finset.sum_comm] at m
  simpa only [Fintype.sum_ite_eq] using m

theorem compress (f : Bits n → ℝ) (m θ : ℝ) (hm : m*θ ∈ Set.Icc (-1:ℝ) 1)
    (ht : θ ∈ Set.Icc (-1:ℝ) 1) :
    (∑ k, Score.observedMass n m θ k * (localizedSignClip 1 (fiberMean f k) - θ)^2) ≤
    ∑ t, signSampleMass n (m*θ) t * (f t - θ)^2 := by
  simp_rw [Score.observedMass_eq_countMass]
  rw [sum_countMass_mul _ _ (fun k => (localizedSignClip 1 (fiberMean f k) - θ)^2)]
  have h (t : Bits n) :
      signSampleMass n (m*θ) t * (localizedSignClip 1 (fiberMean f (bitCount t)) - θ)^2 ≤
      signSampleMass n (m*θ) t * (f t - θ)^2 -
      2*(fiberMean f (bitCount t)-θ)*signSampleMass n (m*θ) t *
        (f t - fiberMean f (bitCount t)) := by
    have g := signSampleMass_nonneg n hm t
    refine (mul_le_mul_of_nonneg_left (localizedSignClip_squared ht _) g).trans ?_
    nlinarith only [mul_nonneg g (sq_nonneg (f t - fiberMean f (bitCount t)))]
  refine (Finset.sum_le_sum fun t _ => h t).trans_eq ?_
  rw [Finset.sum_sub_distrib,zero_cross,sub_zero]

#print axioms compress
end Comparison
