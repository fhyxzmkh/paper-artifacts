import V8Math.ScreenAcceptedRanks

set_option autoImplicit false
set_option maxHeartbeats 335000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

private theorem sum_map_affine (xs : List ℝ) (a b : ℝ) :
    (xs.map (fun x => a*x+b)).sum = a*xs.sum+b*(xs.length:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

theorem acceptedPrefix_affine_eq_topMarks {n opened k : ℕ} (hOpen : opened ≤ n)
    (raw : ℕ → ℝ) (a b : ℝ) (accept : ℕ → Bool) (σ : Equiv.Perm (Fin n)) (mark : Reports n)
    (hs : ∀ i j, i ≤ j → j < opened → a*raw j+b ≤ a*raw i+b)
    (hm : ∀ i : Fin n, mark (σ i) =
      if i.val < opened then (if accept i.val then max 0 (a*raw i.val+b) else 0) else 0)
    (hk : k ≤ Ranks.upperCount mark 0) :
    a*((acceptedPrefix raw accept opened).take k).sum+b*(k:ℝ) =
      -Ranks.total k id (fun i => -mark i) ∧
      ((acceptedPrefix raw accept opened).take k).length = k := by
  let φ (x : ℝ) := a*x+b
  let L := (acceptedPrefix raw accept opened).take k
  let T := (acceptedPrefix (φ ∘ raw) accept opened).take k
  have hE : L.map φ = T := by
    unfold L T
    rw [List.map_take,acceptedPrefix_map]
  obtain ⟨hSum,hLen⟩ := acceptedPrefix_sum_eq_topMarks hOpen (φ ∘ raw) accept σ mark hs hm hk
  have ht : T.length = k := hLen
  have hL : L.length = k := by rw [← hE,List.length_map] at ht; exact ht
  have he : (L.map φ).sum = -Ranks.total k id (fun i => -mark i) :=
    congrArg List.sum hE |>.trans hSum
  rw [sum_map_affine L a b,hL] at he
  exact ⟨he,hL⟩

theorem raw_midpoint_eq_topMarkMidpoint {n k : ℕ} (hk : 0 < k)
    {center upper lower : ℝ} (p q : Reports n)
    (hp : upper-(k:ℝ)*center = -Ranks.total k id (fun i => -p i))
    (hq : (k:ℝ)*center-lower = -Ranks.total k id (fun i => -q i)) :
    (upper+lower)/(2*(k:ℝ))-center =
      (-Ranks.average k id (fun i => -p i)+Ranks.average k id (fun i => -q i))/2 := by
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold Ranks.average
  field_simp [hK]
  linarith only [hp,hq]

end
end V8.RealModel.ScreenReadPlan
