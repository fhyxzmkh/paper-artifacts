import FiniteRank
import RationalSlice
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {J I K : Type} [Fintype J] [Fintype I] {D : Instance I E K}

def probes (A : J → Vec E) : Vec E →ₗ[ℝ] Vec J :=
  LinearMap.pi fun j => pairing (A j)

def strictGap (D : Instance I E K) (A : J → Vec E) :=
  ∀ (i : I) (v : Vec J), v ≠ 0 → ∃ z : E → ℚ, fillable D.y D.W i (ratVec z) ∧
    0 < pairing v (probes A (ratVec z - col D.R i))

def rationalRows (A : J → E → ℚ) := fun j => ratVec (A j)

def errors (A : J → E → ℚ) (r z : E → ℚ) (j : J) : ℚ := ∑ e, A j e * (z e - r e)

omit [Fintype J] [Fintype E] in
theorem mix_fill {i : I} {x y : E → ℚ}
    (hx : fillable D.y D.W i (ratVec x)) (hy : fillable D.y D.W i (ratVec y))
    {q : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    fillable D.y D.W i (ratVec fun e => q*x e + (1-q)*y e) := by
  have h : ratVec (fun e => q*x e + (1-q)*y e) =
      (q:ℝ) • ratVec x + (1-(q:ℝ)) • ratVec y := by ext; simp [ratVec]
  rw [h]
  refine ⟨D.W.add_mem (D.W.smul_mem _ hx.1) (D.W.smul_mem _ hy.1),fun e => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h1 : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have h2 : 0 ≤ 1-(q:ℝ) := sub_nonneg.mpr (by exact_mod_cast hq')
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h2]
    linarith only [mul_le_mul_of_nonneg_left (hx.2 e).1 h1,
      mul_le_mul_of_nonneg_left (hy.2 e).1 h2]
  · intro he;rw [(hx.2 e).2 he,(hy.2 e).2 he];ring

theorem match_all {A : J → E → ℚ} (hg : strictGap D (rationalRows A)) (i : I) :
    ∃ z : E → ℚ, fillable D.y D.W i (ratVec z) ∧
      probes (rationalRows A) (ratVec z - col D.R i) = 0 := by
  let F := errors A (fun e => D.R e i)
  let P := fun z => fillable D.y D.W i (ratVec z)
  have h0 : P 0 := by
    have hh : ratVec (0 : E → ℚ) = 0 := by ext; simp [ratVec]
    unfold P;rw [hh]
    exact ⟨D.W.zero_mem,fun _ => by simp⟩
  have he (z : E → ℚ) (j : J) :
      probes (rationalRows A) (ratVec z - col D.R i) j = (F z j:ℝ) := by
    simp [probes,rationalRows,pair_eq,ratVec,col,F,errors]
  suffices hh : ∃ z, P z ∧ ∀ j ∈ univ, F z j = 0 by
    obtain ⟨z,hz,h⟩ := hh
    exact ⟨z,hz,by ext j; rw [he,h _ (mem_univ _)];simp⟩
  apply rational_slice F univ P ⟨0,h0⟩
  · intro x y hx hy q hq hq'
    refine ⟨_,mix_fill (D := D) hx hy hq hq',fun j => ?_⟩
    unfold F errors
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro e _;ring
  · rintro v ⟨j,_,hj⟩
    obtain ⟨z,hz,h⟩ := hg i v (fun h => hj (congrFun h j))
    simp only [pair_eq,he] at h
    exact ⟨z,hz,h⟩

theorem gap_dim [Nonempty I] {A : J → Vec E} (hg : strictGap D A) :
    finrank ℝ (D.W ⊓ (probes A).ker : Submodule ℝ (Vec E)) + Fintype.card J ≤ finrank ℝ D.W := by
  let T := (probes A).domRestrict D.W
  have hr : finrank ℝ (⊤ : Submodule ℝ (Vec J)) ≤ finrank ℝ T.range := by
    apply dim_test
    intro x _ h
    by_contra hx
    let i := Classical.arbitrary I
    obtain ⟨z,hz,hp⟩ := hg i x hx
    exact hp.ne' (h _ ⟨⟨_,D.W.sub_mem hz.1 (D.cyclic i)⟩,rfl⟩)
  simp only [finrank_top,Vec,finrank_pi] at hr
  have hh : D.W ⊓ (probes A).ker ≤ T.ker.map D.W.subtype := by
    intro v hv
    exact ⟨⟨v,hv.1⟩,hv.2,rfl⟩
  have hb := Submodule.finrank_mono hh
  rw [Submodule.finrank_map_subtype_eq] at hb
  have ht := T.finrank_range_add_finrank_ker
  rw [Nat.add_comm,← ht]
  exact Nat.add_le_add hr hb

theorem multi_rational [Nonempty I] {A : J → E → ℚ}
    (hgap : strictGap D (rationalRows A)) :
    rationalRank D.M D.y + Fintype.card J ≤ finrank ℝ D.W := by
  choose w hw' hs using match_all hgap
  let H := D.H
  let y := D.y
  let M := D.M
  let W := D.W
  let R := D.R
  have hw := D.cyclic
  have hh := D.baseline
  have hr := D.residual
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
  let U := W ⊓ (probes (rationalRows A)).ker
  have hu (v : Vec I) (hv : table M v = 0) : table G v ∈ U := by
    have he : table G v = ∑ i, v i • (col R i - ratVec (w i)) := by
      calc
        _ = table H v - ∑ i, v i • ratVec (w i) := by
          ext e
          simp [G,table_apply,Finset.sum_apply,ratVec,mul_sub,Finset.sum_sub_distrib,mul_comm]
        _ = _ := by rw [hr v hv,table_expand]; simp [R,smul_sub,Finset.sum_sub_distrib]
    rw [he]
    apply U.sum_mem
    intro i _
    apply U.smul_mem
    exact ⟨W.sub_mem (hw i) (hw' i).1,LinearMap.mem_ker.mpr (by rw [← neg_sub, map_neg,hs i,neg_zero])⟩
  exact (Nat.add_le_add_right (rank_chain hg hu).2 _).trans (gap_dim hgap)

#print axioms match_all
#print axioms gap_dim
#print axioms multi_rational
end Wd
end Certificate