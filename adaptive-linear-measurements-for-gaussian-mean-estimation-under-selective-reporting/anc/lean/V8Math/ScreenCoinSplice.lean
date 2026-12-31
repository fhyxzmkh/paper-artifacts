import V8Math.TreeReplayBlockLaw
import V8Math.OrderEvent

open MeasureTheory Set Function
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace V8.RealModel.ScreenCoinSplice
noncomputable section

/-- Coordinates for the upper prefix, all lower coins, and the unused upper suffix. -/
def address {n : ℕ} (t : Fin (n+1)) (i : Fin (n+n)) : Fin (n+n) :=
  if i.val < t.val then i
  else if h : i.val < t.val+n then
    ⟨n+(i.val-t.val), by omega⟩
  else
    ⟨i.val-n, by have := i.isLt; omega⟩

theorem address_prefix {n : ℕ} (t : Fin (n+1)) (i : Fin (n+n)) (hi : i.val < t.val) :
    address t i = i := by
  unfold address
  rw [ite_eq_left hi]

private theorem address_injective {n : ℕ} (t : Fin (n+1)) : Injective (address t) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  have ht : t.val ≤ n := by have := t.isLt; omega
  have hi := i.isLt
  have hj := j.isLt
  have hv (a : Fin (n+n)) : (address t a).val =
      if a.val < t.val then a.val else if a.val < t.val+n then n+(a.val-t.val) else a.val-n := by
    unfold address
    split_ifs <;> rfl
  rw [hv i,hv j] at h'
  split_ifs at h' <;> omega

def fixedSplice {n : ℕ} (t : Fin (n+1)) (x : Reports (n+n)) : Reports (n+n) :=
  fun i => x (address t i)

theorem fixedSplice_law {n : ℕ} (t : Fin (n+1)) :
    MeasurePreserving (fixedSplice t) (uniformSample (n+n)) (uniformSample (n+n)) :=
  TreeSearchParameters.restrict_coordinate_law (fun _ : Fin (n+n) => uniformCoin)
    ⟨address t,address_injective t⟩

theorem fixedSplice_upper {n : ℕ} (t : Fin (n+1)) (x : Reports (n+n)) (i : Fin n)
    (hi : i.val < t.val) :
    fixedSplice t x (Fin.castAdd n i) = x (Fin.castAdd n i) := by
  rw [fixedSplice, address_prefix t (Fin.castAdd n i) hi]

theorem fixedSplice_lower {n : ℕ} (t : Fin (n+1)) (x : Reports (n+n)) (i : Fin n) :
    fixedSplice t x ⟨t.val+i.val,by have := i.isLt; have := t.isLt; omega⟩ =
      x (Fin.natAdd n i) := by
  have h₁ : ¬ t.val+i.val < t.val := by omega
  have h₂ : t.val+i.val < t.val+n := by have := i.isLt; omega
  unfold fixedSplice
  apply congrArg x
  unfold address
  rw [ite_eq_right h₁,dite_eq_left h₂]
  apply Fin.ext
  change n+(t.val+i.val-t.val) = n+i.val
  omega

def adaptiveSplice {n : ℕ} (stop : Reports (n+n) → Fin (n+1)) (x : Reports (n+n)) :
    Reports (n+n) :=
  fixedSplice (stop x) x

theorem adaptiveSplice_meas {n : ℕ} {X : Type} [MeasurableSpace X]
    {stop : X → Fin (n+1)} {coin : X → Reports (n+n)} (hs : Measurable stop)
    (hc : Measurable coin) : Measurable (fun x => fixedSplice (stop x) (coin x)) := by
  have h : Measurable (fun z : Reports (n+n) × Fin (n+1) => fixedSplice z.2 z.1) :=
    measurable_from_prod_countable_left fun t => (fixedSplice_law t).measurable
  exact h.comp (hc.prodMk hs)

/-- A deterministic splice at a stopping index preserves the product uniform law. -/
theorem adaptiveSplice_law {n : ℕ} (stop : Reports (n+n) → Fin (n+1)) (hs : Measurable stop)
    (hp : ∀ x z, (∀ j : Fin (n+n), j.val < (stop x).val → x j = z j) → stop x = stop z) :
    MeasurePreserving (adaptiveSplice stop) (uniformSample (n+n)) (uniformSample (n+n)) := by
  have hm : Measurable (adaptiveSplice stop) :=
    adaptiveSplice_meas hs measurable_id
  have hstop (t : Fin (n+1)) (x : Reports (n+n)) :
      stop (fixedSplice t x) = t ↔ stop x = t := by
    constructor
    · intro h
      have he := hp (fixedSplice t x) x (fun j hj => by
        rw [h] at hj
        rw [fixedSplice, address_prefix t j hj])
      rw [h] at he
      exact he.symm
    · intro h
      have he := hp x (fixedSplice t x) (fun j hj => by
        rw [h] at hj
        rw [fixedSplice, address_prefix t j hj])
      rw [h] at he
      exact he.symm
  refine ⟨hm,?_⟩
  apply Measure.ext
  intro A hA
  let B := fun t : Fin (n+1) => A ∩ {x | stop x = t}
  have hB (t : Fin (n+1)) : MeasurableSet (B t) :=
    hA.inter (hs (measurableSet_singleton t))
  have h₁ : adaptiveSplice stop ⁻¹' A = ⋃ t : Fin (n+1), (fixedSplice t) ⁻¹' B t := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hx
      exact ⟨stop x, hx, (hstop (stop x) x).2 rfl⟩
    · rintro ⟨t,hx,h⟩
      have hx' := (hstop t x).1 h
      simpa only [adaptiveSplice,hx'] using hx
  have h₂ : A = ⋃ t : Fin (n+1), B t := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨stop x,hx,rfl⟩,fun ⟨_,hx,_⟩ => hx⟩
  have hD : Pairwise (Disjoint on B) := by
    intro t u htu
    refine Set.disjoint_left.2 ?_
    intro x ht hu
    have ht' : stop x = t := ht.2
    have hu' : stop x = u := hu.2
    exact htu (ht'.symm.trans hu')
  have hDP : Pairwise (Disjoint on fun t => fixedSplice t ⁻¹' B t) := by
    intro t u htu
    refine Set.disjoint_left.2 ?_
    intro x ht hu
    have ht' : stop x = t := (hstop t x).1 ht.2
    have hu' : stop x = u := (hstop u x).1 hu.2
    exact htu (ht'.symm.trans hu')
  rw [Measure.map_apply hm hA, h₁, measure_iUnion hDP
    (fun t => (fixedSplice_law t).measurable (hB t)), h₂, measure_iUnion hD hB]
  exact tsum_congr fun t => (fixedSplice_law t).measure_preimage (hB t).nullMeasurableSet

end
end V8.RealModel.ScreenCoinSplice
