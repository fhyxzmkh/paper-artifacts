import CausalTree
open Finset Real
noncomputable section
namespace Roster.Depth
open Transfer Scan Draw Oracle Oracle.Noise
variable {T K : ℕ} {σ : Domain}

def adaptive (σ : Domain) (T : ℕ) (hk : 0 < K) : Schedule σ T where
  f L t := 2*√(K:ℝ)*√((peak L 0 t:ℝ)+1)
  pos _ _ := by positivity
  mono L := by
    intro i j h
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have v := peak_le L (le_refl 0) (show 0+i ≤ 0+j by omega)
    exact sqrt_le_sqrt (add_le_add (Nat.cast_le.mpr v) le_rfl)
  past L J k h t l := by
    rw [past_peak h (by omega : 0+t ≤ k)]

theorem charges (L : Book σ T) (u : σ.U)
    (s : Finset (Fin T)) (sub : s ⊆ L.hits u) :
    ∑ t ∈ s, 1 / √((peak L 0 t.val:ℝ)+1) ≤ 2*√(s.card:ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · simp [e]
    let j := s.max' ne
    have hj : j ∈ s := max'_mem _ _
    have h := ih (s.erase j) (erase_ssubset hj) ((erase_subset _ _).trans sub)
    have cap : (s.erase j).card ≤ peak L 0 j.val := by
      have a : s.erase j ⊆ portion L u 0 j.val := by
        intro t ht
        obtain ⟨e,l⟩ := mem_erase.mp ht
        exact mem_filter.mpr ⟨sub l,Nat.zero_le _,by
          rw [zero_add]; exact (lt_of_le_of_ne (le_max' _ _ l) e : t < j)⟩
      unfold peak
      exact (card_le_card a).trans (Finset.le_sup
        (f:=fun v => (portion L v 0 j.val).card) (mem_univ u))
    have c : (↑(s.erase j).card:ℝ)+1 = s.card := by
      exact_mod_cast card_erase_add_one hj
    have e := Charges.inv_step (s.erase j).card
    rw [c] at e
    have u' : 1 / √((peak L 0 j.val:ℝ)+1) ≤ 1 / √(s.card:ℝ) := by
      rw [← c]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (sqrt_le_sqrt (add_le_add (by exact_mod_cast cap) le_rfl))
    rw [← add_sum_erase _ _ hj]
    linarith

theorem allowed (hk : 0 < K) (L : Book σ T) (u : σ.U)
    (cap : (L.hits u).card ≤ K) :
    ∑ t ∈ L.hits u, 1 / (adaptive σ T hk).f L t.val ≤ 1 := by
  have p := charges L u _ (Subset.refl _)
  have r := sqrt_le_sqrt (show (↑(L.hits u).card:ℝ) ≤ K by exact_mod_cast cap)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2*√(K:ℝ))).mp
  rw [mul_sum,mul_one]
  apply le_trans _ (p.trans (by linarith : 2*√((L.hits u).card:ℝ) ≤ 2*√(K:ℝ)))
  apply sum_le_sum
  intro t _
  simp only [adaptive]
  have p' := sqrt_pos.mpr (by positivity : (0:ℝ)<K)
  exact le_of_eq (by field_simp)

theorem size_bound (hk : 0 < K) (ht : 0 < T) (L : Book σ T)
    (M : Mat T) (h : Tested L M) :
    depth T * win 0 T (fun t => ((adaptive σ T hk).f L t)^2) ≤
      1024*(K:ℝ)*trace M := by
  obtain ⟨B,_,rfl⟩ := cholesky M h.1 h.2.1
  let R := trace (cov B)
  let z := fun t => (peak L 0 t:ℝ)+1
  have u : ∑ t ∈ range T, (z t)^2 ≤ 4*R := by
    calc
      _ ≤ 2*win 0 T (fun t => energy (rows B t)+1) := by
        simp only [win,zero_add,mul_sum]
        apply sum_le_sum
        intro t h'
        have l := mem_range.mp h'
        have e := after (peak_test L B h ht 0 t (by omega)) t (by omega) l
        unfold z
        linarith [sq_nonneg ((peak L 0 t:ℝ)-1)]
      _ ≤ _ := by rw [sum_rows]; unfold R; linarith [diag_lower h]
  have cs := sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at cs
  have p : depth T * (∑ i ∈ range T, z i) ≤ 256*R := by
    have r : 0 ≤ R := le_trans (by positivity) (diag_lower h)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have b : (↑T:ℝ)*depth T^2 ≤ 16384*R := event_floor L _ h ht
    have d := mul_le_mul_of_nonneg_left
      (cs.trans (mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ T by positivity))) (sq_nonneg (depth T))
    linarith [mul_le_mul_of_nonneg_right b r]
  have e : win 0 T (fun t => ((adaptive σ T hk).f L t)^2) =
      4*K*∑ t ∈ range T, z t := by
    unfold win
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [adaptive,zero_add,z,mul_pow,sq_sqrt (Nat.cast_nonneg K),
      sq_sqrt (show (0:ℝ) ≤ (peak L 0 i:ℝ)+1 by positivity)]
    ring
  rw [e]
  change _ ≤ 1024*(K:ℝ)*R
  linarith [mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ K by positivity)]

theorem paid (hk : 0 < K) (ht : 0 < T) (L : Book σ T)
    (M : Mat T) (h : Tested L M) {qs : List ℕ} (plan : Plan T qs) :
    T + total (slab L ((adaptive σ T hk).f L)) 0 qs ≤
      1310721 * √((K:ℝ)*depth T) * trace M := by
  let s := adaptive σ T hk
  let W := win 0 T (fun t => (s.f L t)^2)
  have d := (depth_spec ht).1
  have r : 0 ≤ trace M := le_trans (by positivity) (diag_lower h)
  have w0 : 0 ≤ W := win_nn (V:=fun t => (s.f L t)^2) (fun _ => sq_nonneg _) _ _
  have u : depth T*W ≤ 1024*K*trace M := size_bound hk ht L M h
  have t := tree_bill plan ht L M h (s.f L) (fun _ => (s.pos _ _).le) (s.mono L)
  have b : 40960*depth T*√(trace M)*√W ≤ 1310720*√((K:ℝ)*depth T)*trace M := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,sq_sqrt w0,sq_sqrt r,sq_sqrt (mul_nonneg (Nat.cast_nonneg K) d.le)]
    linarith [mul_le_mul_of_nonneg_left u (mul_nonneg d.le r)]
  have v : (1:ℝ) ≤ √((K:ℝ)*depth T) := by
    have p : (1:ℝ) ≤ K := by exact_mod_cast hk
    have q : 1 ≤ depth T := by unfold depth; simp
    simpa using sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le p q)
  have l := t.trans b
  have a := (diag_lower h).trans (le_mul_of_one_le_left r v)
  change (T:ℝ) + total (slab L (s.f L)) 0 qs ≤ _
  linarith

def Guarantees (σ : Domain) (T K : ℕ) (c : ℝ) :=
    ∃ A : Book σ T → Mat T,
      (∀ L J k, Match L J k → ∀ i j : Fin T, i.val < k → j.val < k →
        A L i j = A J i j) ∧
      ∀ L, (∀ u, (L.hits u).card ≤ K) →
        Tested L (A L) ∧ AllOK L (A L) ∧
        ∀ M, Tested L M → trace (A L) ≤ c * trace M

theorem realize_schedule (ht : 0 < T) (s : Schedule σ T) (c : ℝ)
    (budget : ∀ (L : Book σ T) u, (L.hits u).card ≤ K → ∑ t ∈ L.hits u, 1/s.f L t.val ≤ 1)
    (bill : ∀ L M, Tested L M → ∀ {qs}, Plan T qs →
      T + total (slab L (s.f L)) 0 qs ≤ c * trace M) :
    Guarantees σ T K c := by
  obtain ⟨qs,plan⟩ := plan_exists T ht
  obtain ⟨A,p,c,e⟩ := plan_works s plan (a:=0) (by omega)
  let B := fun L => add (eye T) (A L)
  refine ⟨fun L => (B L).mat,?_,?_⟩
  · intro L J k h i j l u
    exact congrArg ((eye T).mat i j + ·) (p L J k h i j l u)
  intro L cap
  have pd : Positive (B L).mat := regular _
  have valid : AllOK L (B L).mat := by
    intro u
    have z := bundle (L.hits u) id (fun _ _ _ _ h => h)
      (fun t => 1 / s.f L t.val) (fun t => one_div_pos.mpr (s.pos L _))
      (budget L u (cap u)) pd
    rw [image_id] at z
    apply z
    intro x
    have eq : portion L u 0 T = L.hits u := by ext; simp [portion]
    have a := e L u x
    rw [useBlock,eq] at a
    unfold B
    rw [form_add]
    apply le_trans _ (le_add_of_nonneg_left ((eye T).pos x))
    apply le_trans _ a
    apply sum_le_sum
    intro t _
    simp only [id,one_div,div_inv_eq_mul,mul_comm,le_refl]
  refine ⟨project pd valid,valid,?_⟩
  intro M h
  unfold B
  rw [trace_add,trace_eye]
  exact (add_le_add le_rfl (c L)).trans (bill L M h plan)


theorem causal (hk : 0 < K) (ht : 0 < T) :
    Guarantees σ T K (1310721 * √((K:ℝ)*depth T)) :=
  realize_schedule ht (adaptive σ T hk) _ (allowed hk) (fun L M h _ p => paid hk ht L M h p)

def flat (σ : Domain) (T : ℕ) (hk : 0 < K) : Schedule σ T where
  f _ _ := K
  pos _ _ := by positivity
  mono _ := monotone_const
  past _ _ _ _ _ _ := rfl

theorem flat_paid (hk : 0 < K) (ht : 0 < T) (L : Book σ T)
    (M : Mat T) (h : Tested L M) {qs : List ℕ} (plan : Plan T qs) :
    T + total (slab L ((flat σ T hk).f L)) 0 qs ≤ 5242881 * K * trace M := by
  let s := flat σ T hk
  have d := (depth_spec ht).1
  have r : 0 ≤ trace M := le_trans (by positivity) (diag_lower h)
  have t := tree_bill plan ht L M h (s.f L) (fun _ => (s.pos _ _).le) (s.mono L)
  have eq : win 0 T (fun t => (s.f L t)^2) = (T:ℝ)*K^2 := by simp [win,s,flat]
  rw [eq] at t
  have b : 40960*depth T*√(trace M)*√((T:ℝ)*K^2) ≤ 5242880*K*trace M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ T*(K:ℝ)^2),mul_pow,sq_sqrt r]
    linarith [mul_le_mul_of_nonneg_right (event_floor L M h ht)
      (mul_nonneg (sq_nonneg (K:ℝ)) r)]
  have l := t.trans b
  have a := (diag_lower h).trans (le_mul_of_one_le_left r
    (show (1:ℝ) ≤ K by exact_mod_cast hk))
  change (T:ℝ) + total (slab L (s.f L)) 0 qs ≤ _
  linarith


theorem constant_tree (hk : 0 < K) (ht : 0 < T) :
    Guarantees σ T K (5242881 * K) := by
  refine realize_schedule ht (flat σ T hk) _ ?_ (fun L M h _ p => flat_paid hk ht L M h p)
  intro L u cap
  simp only [flat,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast cap)

#print axioms charges
#print axioms paid
#print axioms causal
#print axioms constant_tree
end Roster.Depth
