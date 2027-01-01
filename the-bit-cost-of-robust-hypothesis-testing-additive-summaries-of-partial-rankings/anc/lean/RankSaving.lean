import BitRank
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
open Filter Topology Module Submodule
open scoped Classical
namespace Certificate
variable {I E K : Type} [Fintype I] [Fintype E]


def pairing (x : Vec E) : Vec E →ₗ[ℝ] ℝ :=
  ∑ e, x e • (LinearMap.proj e : Vec E →ₗ[ℝ] ℝ)

theorem pair_eq (x v : Vec E) : pairing x v = ∑ e, x e * v e := by
  simp [pairing,LinearMap.sum_apply]

theorem dim_test (W U : Submodule ℝ (Vec E))
    (ht : ∀ x ∈ W, (∀ v ∈ U, pairing x v = 0) → x = 0) :
    finrank ℝ W ≤ finrank ℝ U := by
  let T : W →ₗ[ℝ] Module.Dual ℝ U := {
    toFun := fun x => (pairing x.val).domRestrict U
    map_add' := by
      intro a b
      ext u
      simp [pair_eq,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c a
      ext u
      simp [pair_eq,mul_assoc,Finset.mul_sum] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    exact Subtype.ext (ht x.val x.property (fun v hv => LinearMap.congr_fun hx ⟨v,hv⟩))
  simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hi

def valid (y : E → Vec I) (G : Vec I →ₗ[ℝ] Vec E) :=
  ∀ e, Signs (y e) ((LinearMap.proj e).comp G)

def noTieBias (y : E → Vec I) (G : Vec I →ₗ[ℝ] Vec E) :=
  valid y G ∧ ∀ e i, y e i = 0 → G (Pi.single i 1) e = 0

def exposure (y : E → Vec I) (u : Vec I) (e : E) :=
  ∑ i, if y e i = 0 then |u i| else 0

omit [Fintype E] in
theorem bias_bound {y : E → Vec I} {G H : Vec I →ₗ[ℝ] Vec E}
    (hg : valid y G) (hh : noTieBias y H) (u : Vec I) (e : E) :
    |H u e - G u e| ≤ exposure y u e := by
  have hu : u = ∑ i, u i • (Pi.single i 1 : Vec I) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu,map_sum,map_sum,Finset.sum_apply,Finset.sum_apply,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  have h1 : |G (Pi.single i 1) e| ≤ 1 := (hg e i).1
  have h2 : y e i * H (Pi.single i 1) e = |y e i| := (hh.1 e i).2
  have h3 : y e i * G (Pi.single i 1) e = |y e i| := (hg e i).2
  split
  · next he =>
      rw [hh.2 e i he,mul_zero,zero_sub,abs_neg,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
  · next he => rw [mul_left_cancel₀ he (h2.trans h3.symm),sub_self,abs_zero]

/-- Global signed contrasts. A contrast pays only for the coordinates
on which a score is allowed to depart from its zero-tie version. -/
def Contrasts (M : K → I → ℚ) (y : E → Vec I) (H : Vec I →ₗ[ℝ] Vec E)
    (W : Submodule ℝ (Vec E)) (signal noise : ℝ) : Prop :=
  ∀ x ∈ W, ∃ u, table M u = 0 ∧ signal * mass x ≤ pairing x (H u) ∧
    ∀ e, exposure y u e ≤ noise

theorem no_saving {M : K → I → ℚ} {y : E → Vec I} {H : Vec I →ₗ[ℝ] Vec E}
    {W : Submodule ℝ (Vec E)} {a b : ℝ} (hh : noTieBias y H)
    (hc : Contrasts M y H W a b) (hgap : b < a) (hd : ∀ e, 0 < mass (y e)) :
    finrank ℝ W ≤ rankCost M y := by
  obtain ⟨G,hg,hr⟩ := rank_attained M y hd
  rw [stacked,Nat.add_sub_cancel_left] at hr
  rw [← hr]
  apply dim_test
  intro x hx hz
  obtain ⟨u,hu,hs,he⟩ := hc x hx
  have h0 := hz (G u) ⟨u,hu,rfl⟩
  have hle : pairing x (H u) ≤ b * mass x := by
    rw [← sub_zero (pairing x (H u)),← h0,← map_sub,pair_eq,mass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [Pi.sub_apply,mul_comm b]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((bias_bound hg hh u e).trans (he e)) (abs_nonneg _))
  by_contra hne
  obtain ⟨e,he'⟩ := Function.ne_iff.mp hne
  have hp : 0 < mass x :=
    (abs_pos.mpr he').trans_le (Finset.single_le_sum (f := fun j => |x j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  exact (mul_lt_mul_of_pos_right hgap hp).not_ge (hs.trans hle)


def ratCosts (M : K → I → ℚ) (y : E → Vec I) : Set ℕ :=
  {d | ∃ H : E → I → ℚ, valid y (table H) ∧
    finrank ℝ ((table M).ker.map (table H)) = d}

def rationalRank (M : K → I → ℚ) (y : E → Vec I) : ℕ := sInf (ratCosts M y)

theorem rank_chain {M : K → I → ℚ} {y : E → Vec I} {H : E → I → ℚ}
    {W : Submodule ℝ (Vec E)} (hh : valid y (table H))
    (hw : ∀ v, table M v = 0 → table H v ∈ W) :
    rankCost M y ≤ rationalRank M y ∧ rationalRank M y ≤ finrank ℝ W := by
  have he : finrank ℝ ((table M).ker.map (table H)) ∈ ratCosts M y := ⟨H,hh,rfl⟩
  constructor
  · obtain ⟨G,hg,hr⟩ := Nat.sInf_mem (s := ratCosts M y) ⟨_,he⟩
    apply Nat.sInf_le (s := costs M y)
    exact ⟨table G,hg,by rw [stacked,Nat.add_sub_cancel_left];exact hr⟩
  · apply (Nat.sInf_le he).trans
    apply Submodule.finrank_mono
    rintro v ⟨u,hu,rfl⟩
    exact hw u hu

def col (R : E → I → ℚ) (i : I) : Vec E := fun e => (R e i : ℝ)

omit [Fintype E] in
theorem table_col (R : E → I → ℚ) (i : I) :
    table R (Pi.single i 1) = col R i := by
  ext e
  simp [table_apply,col,Pi.single_apply]

omit [Fintype E] in
theorem table_expand (R : E → I → ℚ) (v : Vec I) :
    table R v = ∑ i, v i • col R i := by
  ext e
  simp [table_apply,Finset.sum_apply,col,mul_comm]

def fillable (y : E → Vec I) (W : Submodule ℝ (Vec E)) (i : I) (z : Vec E) : Prop :=
  z ∈ W ∧ ∀ e, |z e| ≤ 1 ∧ (y e i ≠ 0 → z e = 0)

def ratVec (a : E → ℚ) : Vec E := fun e => (a e:ℝ)

omit [Fintype I] in
theorem match_column {y : E → Vec I} {W : Submodule ℝ (Vec E)} {i : I}
    (a z r : E → ℚ) (hz : fillable y W i (ratVec z))
    (h : |pairing (ratVec a) (ratVec r)| < pairing (ratVec a) (ratVec z)) :
    ∃ w : E → ℚ, fillable y W i (ratVec w) ∧
      pairing (ratVec a) (ratVec w) = pairing (ratVec a) (ratVec r) := by
  let q := (∑ e, a e * r e) / (∑ e, a e * z e)
  have hq : (q:ℝ) = pairing (ratVec a) (ratVec r) / pairing (ratVec a) (ratVec z) := by
    simp [q,pair_eq,ratVec]
  have hp := (abs_nonneg _).trans_lt h
  have ht : |(q:ℝ)| ≤ 1 := by
    rw [hq,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact h.le
  refine ⟨fun e => q * z e,?_⟩
  rw [show ratVec (fun e => q * z e) = (q:ℝ) • ratVec z by ext; simp [ratVec]]
  refine ⟨⟨W.smul_mem _ hz.1,fun e => ?_⟩,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul]
    exact ⟨by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hz.2 e).1,
      fun he => by rw [(hz.2 e).2 he,mul_zero]⟩
  · rw [map_smul,smul_eq_mul,hq,div_mul_cancel₀ _ hp.ne']


/-- Simultaneous rational correction on all reports, with a proof of
strict dimension loss on the image of the table kernel. -/
theorem save_one [Nonempty I] {M : K → I → ℚ} {y : E → Vec I}
    {H R : E → I → ℚ} {W : Submodule ℝ (Vec E)}
    (hh : noTieBias y (table H))
    (hr : ∀ v, table M v = 0 → table H v = table R v)
    (hw : ∀ i, col R i ∈ W) (a : E → ℚ)
    (hc : ∀ i, ∃ z : E → ℚ, fillable y W i (ratVec z) ∧
      |pairing (ratVec a) (col R i)| < pairing (ratVec a) (ratVec z)) :
    rationalRank M y < finrank ℝ W := by
  have ha (i : I) : ∃ w : E → ℚ, fillable y W i (ratVec w) ∧
      pairing (ratVec a) (ratVec w) = pairing (ratVec a) (col R i) := by
    obtain ⟨z,hz,h⟩ := hc i
    exact match_column a z (fun e => R e i) hz h
  choose w hw' hs using ha
  let G := fun e i => H e i - w i e
  have hg : valid y (table G) := by
    intro e i
    have he := hh.1 e i
    change |table H (Pi.single i 1) e| ≤ 1 ∧ y e i * table H (Pi.single i 1) e = |y e i| at he
    change |table G (Pi.single i 1) e| ≤ 1 ∧ y e i * table G (Pi.single i 1) e = |y e i|
    rw [show table G (Pi.single i 1) e = table H (Pi.single i 1) e - ratVec (w i) e by
      simp [table_col,G,col,ratVec]]
    by_cases ht : y e i = 0
    · rw [hh.2 e i ht,zero_sub,abs_neg,ht,zero_mul,abs_zero]
      exact ⟨((hw' i).2 e).1,rfl⟩
    · rwa [((hw' i).2 e).2 ht, sub_zero]
  let U := W ⊓ (pairing (ratVec a)).ker
  have hlu : U < W := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    obtain ⟨z,hz,hp⟩ := hc (Classical.arbitrary I)
    exact (abs_nonneg _).trans_lt hp |>.ne' ((h hz.1).2 : pairing (ratVec a) (ratVec z) = 0)
  have hu (v : Vec I) (hv : table M v = 0) : table G v ∈ U := by
    have he : table G v = ∑ i, v i • (col R i - ratVec (w i)) := by
      calc
        _ = table H v - ∑ i, v i • ratVec (w i) := by
          ext e
          simp [G,table_apply,Finset.sum_apply,ratVec,mul_sub,Finset.sum_sub_distrib,mul_comm]
        _ = _ := by rw [hr v hv,table_expand]; simp [smul_sub,Finset.sum_sub_distrib]
    rw [he]
    apply U.sum_mem
    intro i _
    apply U.smul_mem
    exact ⟨W.sub_mem (hw i) (hw' i).1,LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr (hs i).symm)⟩
  exact (rank_chain hg hu).2.trans_lt (Submodule.finrank_lt_finrank_of_lt hlu)

end Certificate