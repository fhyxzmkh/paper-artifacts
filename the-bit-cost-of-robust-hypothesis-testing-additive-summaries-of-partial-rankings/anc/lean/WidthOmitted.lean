import WidthCompletion
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd

variable {I E K S : Type} [Fintype I] [Fintype E] {s k n : ℕ}
variable {D : Instance I E K} {o : I → S} {j : S} {idx : E ≃ Fin n}
variable {l r : E → Fin k}

def inside (l r : E → Fin k) (t : Finset (Fin k)) :=
  univ.filter fun e => l e ∈ t ∧ r e ∈ t

theorem on_support (hs : Simple l r) (hc : Fintype.card E = k.choose 2) (t : Finset (Fin k))
    (f : Fin k → Fin k → ℝ) (hz : ∀ i, f i i = 0) :
    ∑ i ∈ t, ∑ j ∈ t, f i j = ∑ e ∈ inside l r t, (f (l e) (r e) + f (r e) (l e)) := by
  let g := fun i j => if i ∈ t then (if j ∈ t then f i j else 0) else 0
  have he := full_edges hs hc g (by intro i; simp [g,hz])
  have h1 (i) : ∑ j, g i j = if i ∈ t then ∑ j ∈ t, f i j else 0 := by
    by_cases hi : i ∈ t <;> simp [g,hi]
  simp_rw [h1] at he
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at he
  rw [he,inside,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases ha : l e ∈ t <;> by_cases hb : r e ∈ t <;> simp [g,ha,hb]

theorem inside_count (hs : Simple l r) (hc : Fintype.card E = k.choose 2) (t : Finset (Fin k)) :
    ((inside l r t).card:ℝ) = t.card * (t.card-1:ℝ)/2 := by
  let f := fun i j : Fin k => (1:ℝ) - if i = j then 1 else 0
  have he := on_support hs hc t f (by simp [f])
  have ha (i) (hi : i ∈ t) : ∑ j ∈ t, f i j = (t.card:ℝ)-1 := by
    simp [f,sum_sub_distrib,hi]
  have hb (e : E) : f (l e) (r e) + f (r e) (l e) = 2 := by
    norm_num [f,hs.distinct e,(hs.distinct e).symm]
  rw [sum_congr rfl ha] at he
  simp only [hb,sum_const,nsmul_eq_mul] at he
  linarith only [he]

def inc (l r : E → Fin k) (v : Fin k) (e : E) : ℚ :=
  (if l e = v then 1 else 0) - (if r e = v then 1 else 0)

def maskedRow (l r : E → Fin k) (t : Finset (Fin k)) (v : Fin k) (e : E) : ℝ :=
  if e ∈ inside l r t then (inc l r v e:ℝ) else 0

theorem degree_bound (hs : Simple l r) (hc : Fintype.card E = k.choose 2)
    (t : Finset (Fin k)) (v : Fin k) :
    ∑ e, maskedRow l r t v e ^ 2 ≤ (t.card:ℝ) := by
  let f := fun i j : Fin k => if i=v then ((1:ℝ) - if j=v then 1 else 0) else 0
  have h := on_support hs hc t f (by intro i; by_cases he : i=v <;> simp [he,f])
  have he : ∑ e, maskedRow l r t v e ^ 2 = ∑ i ∈ t, ∑ j ∈ t, f i j := by
    rw [h,inside,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases he : l e ∈ t ∧ r e ∈ t
    · rw [ite_eq_left he,maskedRow,ite_eq_left (show e ∈ inside l r t from mem_filter.mpr ⟨mem_univ _,he⟩)]
      by_cases hl : l e = v
      · have hr := (hs.distinct e).symm.trans_eq hl
        norm_num [f,inc,hl,hr]
      · by_cases hr : r e = v <;> norm_num [f,inc,hl,hr]
    · simp [maskedRow,inside,he]
  rw [he]
  apply le_trans (b := ∑ i ∈ t, if i=v then (t.card:ℝ) else 0)
  · apply sum_le_sum
    intro i _
    by_cases h : i=v
    · simp only [f,h,ite_true]
      exact (sum_le_sum (fun j _ => sub_le_self (1:ℝ)
        (by split <;> norm_num : 0 ≤ if j=v then (1:ℝ) else 0))).trans (by simp)
    · simp [f,h]
  simp only [sum_ite_eq']
  split <;> simp


def divAt (l r : E → Fin k) (t : Finset (Fin k)) (a : E → ℚ) (v : Fin k) :=
  ∑ e ∈ inside l r t, a e * inc l r v e

theorem div_zero (l r : E → Fin k) (t : Finset (Fin k)) (a : E → ℚ) :
    ∑ i ∈ t, divAt l r t a i = 0 := by
  unfold divAt
  rw [sum_comm]
  apply sum_eq_zero
  intro e he
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  rw [← mul_sum]
  simp [inc,sum_sub_distrib,hl,hr]

theorem div_out (l r : E → Fin k) (t : Finset (Fin k)) (a : E → ℚ)
    {v : Fin k} (hv : v ∉ t) : divAt l r t a v = 0 := by
  apply sum_eq_zero
  intro e he
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  simp [inc,ne_of_mem_of_not_mem hl hv,ne_of_mem_of_not_mem hr hv]

theorem laplace (hs : Simple l r) (hc : Fintype.card E = k.choose 2)
    (t : Finset (Fin k)) (a : E → ℚ) (v : Fin k) :
    divAt l r t (fun e => divAt l r t a (l e)-divAt l r t a (r e)) v = t.card * divAt l r t a v := by
  let d := divAt l r t a
  by_cases hv : v ∈ t
  · let f := fun i j => if i=v then ((d i:ℝ) - d j) else 0
    have he := on_support hs hc t f (by simp [f])
    have hd : ∑ i ∈ t, (d i:ℝ) = 0 := by exact_mod_cast div_zero l r t a
    have hl : ∑ i ∈ t, ∑ j ∈ t, f i j = t.card * (d v:ℝ) := by
      rw [sum_eq_single v]
      · simp [f,sum_sub_distrib,hd]
      · intro i _ hi; simp [f,hi]
      · exact fun h => (h hv).elim
    have hr (e) : f (l e) (r e) + f (r e) (l e) =
        (((d (l e) - d (r e)) * inc l r v e:ℚ):ℝ) := by
      by_cases h : l e = v <;> by_cases h' : r e = v <;> simp [f,inc,h,h']
    rw [hl] at he
    simp_rw [hr] at he
    change ∑ e ∈ inside l r t, (d (l e)-d (r e))*inc l r v e = (t.card:ℚ)*d v
    exact_mod_cast he.symm
  · rw [div_out _ _ _ _ hv,div_out _ _ _ _ hv,mul_zero]

theorem adjust_mem (G : GraphModel D l r) (hs : Simple l r) (t : Finset (Fin k))
    (ht : t.card = s) (hp : 0 < s) (a : E → ℚ)
    (d : Fin k → ℚ) (hd : ∀ i ∈ t, d i = divAt l r t a i) :
    ratVec (fun e => if e ∈ inside l r t then a e - (d (l e)-d (r e))/s else 0) ∈ D.W := by
  rw [G.cycles,LinearMap.mem_ker]
  ext v
  let i := v.val
  let b := divAt l r t a
  let u := fun e => b (l e)-b (r e)
  have hu : divAt l r t u i = (s:ℚ)*b i := by
    have he := laplace hs (by simpa using G.edges) t a i
    rw [ht] at he
    exact he
  have hz : ∑ e ∈ inside l r t, (a e - u e/s) * inc l r i e = 0 := by
    simp only [sub_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div]
    change b i - divAt l r t u i / s = _
    rw [hu,mul_div_cancel_left₀ _ (by positivity),sub_self]
  have he : ∑ e, inc l r i e * (if e ∈ inside l r t then
      a e - (d (l e)-d (r e))/s else 0) = 0 := by
    apply Eq.trans _ hz
    rw [inside,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : l e ∈ t ∧ r e ∈ t
    · simp only [mem_filter,mem_univ,true_and,h,ite_true,hd _ h.1,hd _ h.2]
      exact mul_comm _ _
    · simp [h]
  have he' := congrArg (Rat.cast : ℚ → ℝ) he
  simp only [inc] at he'
  push_cast at he'
  simp [incidence,pair_eq,ratVec,i,apply_ite (fun q : ℚ => (q:ℝ))] at he' ⊢
  refine Eq.trans ?_ he'
  apply sum_congr rfl
  intro e _
  by_cases h1 : l e = v.val <;> by_cases h2 : r e = v.val <;> simp [h1,h2]


def omitted (G : GraphModel D l r) (hs : Simple l r)
    (t : Finset (Fin k)) (ht : t.card = s) (hp : 0 < s)
    (ho : ∀ i, o i = j → ∀ e, l e ∈ t → r e ∈ t → D.y e i = 0)
    (idx : E ≃ Fin n) : Omitted D o j idx s ↥t := by
  have hc : Fintype.card E = k.choose 2 := by simpa using G.edges
  let v := (card_pos.mp (show 0 < t.card by omega)).choose
  have hv : v ∈ t := (card_pos.mp (show 0 < t.card by omega)).choose_spec
  let a := fun u => if h : u ∈ t then (⟨u,h⟩:t) else ⟨v,hv⟩
  refine ⟨by simp [ht],inside l r t,by rw [inside_count hs hc,ht],
    fun i hi e he => ho i hi e (mem_filter.mp he).2.1 (mem_filter.mp he).2.2,
    fun e => a (l e),fun e => a (r e),fun u => maskedRow l r t u.val,
    fun u => by rw [← ht]; exact degree_bound hs hc _ _,
    fun x u => divAt l r t (signs idx x) u.val,?_,?_⟩
  · intro x u
    rw [pair_eq,divAt,Rat.cast_sum,inside,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : l e ∈ t ∧ r e ∈ t <;> simp [maskedRow,ratVec,inside,h]
  · intro x
    exact adjust_mem G hs t ht hp (signs idx x) (fun i => divAt l r t (signs idx x) (a i).val)
      (fun i hi => by simp [a,hi])

end Wd
end Certificate