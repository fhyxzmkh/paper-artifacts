import Realize

open Finset
noncomputable section
namespace Roster.Draw
open Scan
variable {n w T m r : ℕ} {σ α : Type}

/-- Real identities consist of a label and a scan index. A padding or
    otherwise unused round has its own fresh identity in the right summand. -/
abbrev Identity (T m w : ℕ) := (Fin w × Fin (m+1)) ⊕ Fin T

def assigned (L : Layout σ T m w) (t : Fin T) (z : Fin w × Fin (m+1)) :=
  ∃ a, z.1 ∈ L.labels a ∧ L.hit a z.1 z.2 = t

def roster (L : Layout σ T m w) (t : Fin T) : Identity T m w := by
  classical
  exact if h : ∃ z, assigned L t z then Sum.inl h.choose else Sum.inr t

theorem hit_bounds (L : Layout σ T m w) (a : σ) (o : Fin w) (i : Fin (m+1)) :
    L.start a ≤ (L.hit a o i).val ∧ (L.hit a o i).val < L.start a + (m+1)*w := by
  have h := Nat.mul_le_mul_right w i.isLt
  rw [Nat.succ_mul] at h
  simp only [Layout.hit]
  omega

theorem unique_stage (L : Layout σ T m w) {a b : σ} {o u : Fin w}
    {i j : Fin (m+1)} (h : L.hit a o i = L.hit b u j) : a = b := by
  have x := hit_bounds L a o i
  have y := hit_bounds L b u j
  rw [h] at x
  by_contra ne
  rcases L.apart a b ne with l | l <;> omega

theorem unique_id (L : Layout σ T m w) {t : Fin T} {x y : Fin w × Fin (m+1)}
    (hx : assigned L t x) (hy : assigned L t y) : x = y := by
  obtain ⟨a,_,e⟩ := hx
  obtain ⟨b,_,d⟩ := hy
  have eq := e.trans d.symm
  obtain rfl := unique_stage L eq
  have h := congrArg Fin.val eq
  simp only [Layout.hit] at h
  have ij : x.2.val = y.2.val := by
    rcases lt_trichotomy x.2.val y.2.val with u|u|u
    · have l := Nat.mul_le_mul_right w u
      rw [Nat.succ_mul] at l
      omega
    · exact u
    · have l := Nat.mul_le_mul_right w u
      rw [Nat.succ_mul] at l
      omega
  rw [ij] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext ij)

theorem real_iff (L : Layout σ T m w) (t : Fin T) (z : Fin w × Fin (m+1)) :
    roster L t = Sum.inl z ↔ assigned L t z := by
  unfold roster
  split
  · rename_i h
    simp only [Sum.inl.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec, fun hz => unique_id L h.choose_spec hz⟩
  · rename_i h
    exact iff_of_false (by simp) (fun he => h ⟨z,he⟩)

theorem filler (L : Layout σ T m w) (t a : Fin T) (h : roster L t = Sum.inr a) :
    t = a := by
  unfold roster at h
  split at h <;> simp_all

def support (L : Layout σ T m w) (u : Identity T m w) :=
  univ.filter (fun t => roster L t = u)

variable [Fintype σ]

theorem exact_support (L : Layout σ T m w) (z : Fin w × Fin (m+1)) :
    support L (Sum.inl z) = (L.visits z.1).image (fun a => L.hit a z.1 z.2) := by
  ext t
  simp only [support,Layout.visits,mem_filter,mem_univ,true_and,mem_image,real_iff,assigned]

theorem actual_cap {F : Bundle n T m w r} (hf : Layered F)
    (p : Fin r) (u : Identity T m w) : (support (F.L p) u).card ≤ 2^n := by
  cases u with
  | inl z =>
    rw [exact_support]
    exact card_image_le.trans (hf.2.2.2.1 p _)
  | inr j =>
    have sub : support (F.L p) (Sum.inr j) ⊆ {j} :=
      fun t ht => mem_singleton.mpr (filler _ _ _ (mem_filter.mp ht).2)
    exact (card_le_card sub).trans (by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide))

omit [Fintype σ] in
theorem start_le (L : Layout σ T m w) {a b : σ} {o : Fin w} {i : Fin (m+1)}
    (h : (L.hit b o i).val < L.start a + (m+1)*w) : L.start b ≤ L.start a := by
  by_cases e : a = b
  · exact e ▸ le_rfl
  · have hb := hit_bounds L b o i
    rcases L.apart a b e with k|k <;> omega

omit [Fintype σ] in
theorem same_prefix (F : Family α σ T m w) {x y : α} {a : σ}
    (h : F.same x y a) (t : Fin T) (ht : t.val < (F.L x).start a + (m+1)*w) :
    roster (F.L x) t = roster (F.L y) t := by
  have eq (z : Fin w × Fin (m+1)) : assigned (F.L x) t z ↔ assigned (F.L y) t z := by
    have hits (b : σ) : (F.L x).hit b z.1 z.2 = (F.L y).hit b z.1 z.2 := by
      apply Fin.ext
      simp only [Layout.hit,F.clock x y b]
    constructor
    · rintro ⟨b,u,v⟩
      have d := start_le (F.L x) (a := a) (o := z.1) (i := z.2) (b := b) (by rwa [v])
      exact ⟨b, h b d ▸ u,(hits b).symm.trans v⟩
    · rintro ⟨b,u,v⟩
      have d := start_le (F.L x) (a := a) (o := z.1) (i := z.2) (b := b) (by rwa [hits b,v])
      exact ⟨b, (h b d).symm ▸ u,(hits b).trans v⟩
  cases e : roster (F.L x) t with
  | inl z => exact ((real_iff _ _ z).mpr ((eq z).mp ((real_iff _ _ z).mp e))).symm
  | inr z =>
    cases f : roster (F.L y) t with
    | inr v => rw [← filler _ _ _ e, ← filler _ _ _ f]
    | inl v =>
      have ne := (real_iff (F.L x) t v).mpr ((eq v).mpr ((real_iff _ _ v).mp f))
      rw [e] at ne
      contradiction

/-- A unit-box change on the time set of one real or filler identity. -/
def PrivateRows (L : Layout σ T m w) (B : Mat T) :=
  Sym B ∧ Positive B ∧
  ∀ (u : Identity T m w) (z : Fin T → ℝ), (∀ t, |z t| ≤ 1) →
    Covers B (fun j => ∑ t ∈ support L u, z t * (if t ≤ j then 1 else 0))

def RowPolicy (F : Family α σ T m w) (B : α → Mat T) :=
  (∀ p, PrivateRows (F.L p) (B p)) ∧
  ∀ p q (endTime : ℕ),
    (∀ t : Fin T, t.val < endTime → roster (F.L p) t = roster (F.L q) t) →
    ∀ i j : Fin T, i.val < endTime → j.val < endTime → B p i j = B q i j

theorem row_tests (L : Layout σ T m w) (B : Mat T) (h : PrivateRows L B) :
    L.Gaussian B := by
  classical
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro i
    let z := fun t : Fin T => if t = i then (1:ℝ) else 0
    have hz : ∀ t, |z t| ≤ 1 := by intro t; unfold z; split <;> norm_num
    have f := h.2.2 (roster L i) z hz
    have eq (j : Fin T) : (∑ t ∈ support L (roster L i), z t * (if t ≤ j then 1 else 0)) =
        if i ≤ j then (1:ℝ) else 0 := by
      rw [sum_eq_single_of_mem i (by simp [support]) (fun t _ ne => by simp [z,ne])]
      simp [z]
    simp_rw [eq] at f
    exact f
  · intro o i sign hx
    let hit := fun a => L.hit a o i
    let z := fun t => ∑ a, if hit a = t then sign a else 0
    have ev (a : σ) : z (hit a) = sign a := by
      unfold z
      rw [sum_eq_single_of_mem a (mem_univ _) (fun j _ ne => by
        simp [show hit j ≠ hit a from fun eq => ne (unique_stage L eq)])]
      simp
    have hz (t : Fin T) : |z t| ≤ 1 := by
      by_cases e : ∃ a, hit a = t
      · obtain ⟨a,rfl⟩ := e
        rw [ev]
        rcases hx a with h' | h' <;> rw [h'] <;> norm_num
      · have ze : z t = 0 :=
          sum_eq_zero (fun j _ => by simp [show hit j ≠ t from fun d => e ⟨j,d⟩])
        simp [ze]
    have f := h.2.2 (Sum.inl (o,i)) z hz
    have inj : Function.Injective hit := fun _ _ eq => unique_stage L eq
    have eq (j : Fin T) :
        (∑ t ∈ support L (Sum.inl (o,i)), z t * (if t ≤ j then 1 else 0)) =
        ∑ a ∈ L.visits o, sign a * (if L.hit a o i ≤ j then 1 else 0) := by
      rw [exact_support,sum_image inj.injOn]
      exact sum_congr rfl fun a _ => by rw [ev]
    simp_rw [eq] at f
    exact f

theorem policy (F : Family α σ T m w) (B : α → Mat T) (h : RowPolicy F B) : F.Policy B :=
  ⟨fun p => row_tests _ _ (h.1 p),
   fun x y _a same => h.2 x y _ (same_prefix F same)⟩

/-- A finite public single-reporter instance, before drawing any noise.
    The second conclusion is normalized by the four-adic scan depth. -/
theorem concrete (h T m w : ℕ) (hw : size h ≤ w)
    (fits : (2^h)^3 * ((m+1)*w) ≤ T) (hm : 4 ≤ m) :
    ∃ (r : ℕ) (F : Bundle h T m w r),
      Layered F ∧ Writes F ∧
      (∀ p u, (support (F.L p) u).card ≤ 2^h) ∧
      (∀ p, ∃ z, Alloc F p z ∧ fee z ≤ 5*((2:ℝ)^h)^3) ∧
      ∀ B, RowPolicy F B → ∃ p,
        weight m w (level m) * ((2:ℝ)^h)^4 ≤ 1024 * trace (B p) := by
  obtain ⟨r,F,reg,wr,hard⟩ := realize h T m w hw fits
  exact ⟨r,F,reg,wr,actual_cap reg,offline_alloc wr,
    fun B pol => F.forced_trace B (policy F B pol) hm hard⟩

#print axioms exact_support
#print axioms actual_cap
#print axioms same_prefix
#print axioms row_tests
#print axioms policy
#print axioms concrete
end Roster.Draw
