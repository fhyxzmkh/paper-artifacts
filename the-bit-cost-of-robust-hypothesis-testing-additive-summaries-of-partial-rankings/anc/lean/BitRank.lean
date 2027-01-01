import BitCore
open Filter Topology Module Submodule
noncomputable section
namespace Certificate
variable {I J K : Type} [Fintype I]

open scoped Classical

def table (M : K → I → ℚ) : Vec I →ₗ[ℝ] Vec K :=
  LinearMap.pi fun k => ∑ i, (M k i : ℝ) • (LinearMap.proj i : Vec I →ₗ[ℝ] ℝ)

theorem table_apply (M : K → I → ℚ) (x : Vec I) (k : K) :
    table M x k = ∑ i, (M k i : ℝ) * x i := by
  simp [table, LinearMap.sum_apply]

def free (M : K → I → ℚ) : Hist I →+ Vec K :=
  (table M).toAddMonoidHom.comp (liftZ I)

theorem stacked (T : Vec I →ₗ[ℝ] Vec K) (G : Vec I →ₗ[ℝ] Vec J) :
    finrank ℝ (T.prod G).range = finrank ℝ T.range + finrank ℝ (T.ker.map G) := by
  have h1 := (T.prod G).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at h1
  have h2 := T.finrank_range_add_finrank_ker
  have h3 := (G.domRestrict T.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq T.ker, Submodule.map_comap_eq,
    Submodule.range_subtype] at h3
  omega

theorem rational_move (M : K → I → ℚ) (ht : ∃ k, ∀ i, M k i = 1)
    (v : I → ℚ) (hv : table M (fun i => (v i : ℝ)) = 0) :
    (fun i => (v i : ℝ)) ∈ freeSpace (free M) := by
  let D := ∏ i, (v i).den
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (v i).den_ne_zero
  have hz : ∀ i, ∃ z : ℤ, (D:ℝ) * (v i:ℝ) = z := by
    intro i
    obtain ⟨m,hm⟩ : (v i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i)
    refine ⟨(m:ℤ) * (v i).num, ?_⟩
    have he : ((v i).den:ℝ) * (v i:ℝ) = ((v i).num:ℝ) := by
      exact_mod_cast Rat.den_mul_eq_num (v i)
    rw [hm]
    push_cast
    rw [← he]
    ring
  choose z h using hz
  have hd' : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  apply ((freeSpace (free M)).smul_mem_iff hd').mp
  have he : liftZ I z = (D:ℝ) • (fun i => (v i : ℝ)) := funext fun i => (h i).symm
  have hf : table M (liftZ I z) = 0 := by rw [he,map_smul,hv,smul_zero]
  apply Submodule.subset_span
  refine ⟨z,?_,hf,he⟩
  obtain ⟨k,hk⟩ := ht
  have hk' := congrFun hf k
  rw [table_apply] at hk'
  have hs : ∑ i, (z i:ℝ) = 0 := by simpa [hk,liftZ] using hk'
  unfold tangent
  exact_mod_cast hs

/- Expand the finitely many entries over a rational basis of the reals.
Every coefficient vector is still killed by the rational table. -/
theorem real_kernel (M : K → I → ℚ) (ht : ∃ k, ∀ i, M k i = 1) :
    (table M).ker ≤ freeSpace (free M) := by
  intro x hx
  have hx' := LinearMap.mem_ker.mp hx
  let b := Basis.ofVectorSpace ℚ ℝ
  let t := Finset.univ.biUnion fun i => (b.repr (x i)).support
  let v := fun j i => (b.repr (x i)) j
  have h : x = ∑ j ∈ t, b j • (fun i => (v j i:ℝ)) := by
    ext i
    have hs : (b.repr (x i)).support ⊆ t :=
      fun j hj => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hj⟩
    have he := b.linearCombination_repr (x i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at he
    rw [Finset.sum_apply]
    simpa only [v,Pi.smul_apply,smul_eq_mul,Rat.smul_def,mul_comm] using he.symm
  rw [h]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply rational_move M ht (v j)
  ext k
  rw [table_apply,Pi.zero_apply]
  have hk : ∑ i, (M k i) • x i = 0 := by
    simpa only [table_apply,Rat.smul_def,Pi.zero_apply] using congrFun hx' k
  have hj := congrArg (b.coord j) hk
  simp only [map_sum,map_smul,map_zero,Basis.coord_apply,smul_eq_mul] at hj
  unfold v
  exact_mod_cast hj


def Signs (y : Vec I) (f : Vec I →ₗ[ℝ] ℝ) : Prop :=
  ∀ i, |f (Pi.single i 1)| ≤ 1 ∧ y i * f (Pi.single i 1) = |y i|

theorem score_signs {y : Vec I} {f : Vec I →ₗ[ℝ] ℝ} (hf : Score y f) :
    Signs y f := by
  have he : ∀ i (t : ℝ), mass (Pi.single i t : Vec I) = |t| := by
    intro i t
    simp [mass, Pi.single_apply,apply_ite abs]
  have hle : ∀ i ∈ Finset.univ, f (Pi.single i (y i)) ≤ |y i| :=
    fun i _ => (hf.1 _).trans_eq (he i (y i))
  have hs : ∑ i, f (Pi.single i (y i)) = ∑ i, |y i| := by
    rw [← map_sum, Finset.univ_sum_single]
    exact hf.2
  intro i
  constructor
  · have h1 := hf.1 (Pi.single i 1)
    have h2 := hf.1 (-Pi.single i 1)
    rw [he,abs_one] at h1
    rw [map_neg,show mass (-Pi.single i 1 : Vec I) = 1 by
      simpa [mass] using he i 1] at h2
    exact abs_le.mpr ⟨by linarith,h1⟩
  · have h := (Finset.sum_eq_sum_iff_of_le hle).mp hs i (Finset.mem_univ i)
    rw [show (Pi.single i (y i) : Vec I) = y i • Pi.single i 1 by
      ext j; simp [Pi.single_apply]] at h
    simpa using h


def costs (M : K → I → ℚ) (y : J → Vec I) : Set ℕ :=
  {d | ∃ G : Vec I →ₗ[ℝ] Vec J,
    (∀ j, Signs (y j) ((LinearMap.proj j).comp G)) ∧
    finrank ℝ ((table M).prod G).range - finrank ℝ (table M).range = d}

def rankCost (M : K → I → ℚ) (y : J → Vec I) : ℕ := sInf (costs M y)

theorem rank_attained (M : K → I → ℚ) (y : J → Vec I) (hd : ∀ j, 0 < mass (y j)) :
    rankCost M y ∈ costs M y := by
  have h : ∀ j, ∃ g, Score (y j) g := by
    intro j
    obtain ⟨g,hg,_⟩ := support_score ⊥ (y j) (hd j) (by simp)
    exact ⟨g,hg⟩
  choose g hg using h
  apply Nat.sInf_mem
  exact ⟨_,LinearMap.pi g,fun j => score_signs (hg j),rfl⟩

theorem rank_bridge (M : K → I → ℚ) (ht : ∃ k, ∀ i, M k i = 1) (y : J → Vec I) :
    RankBound (free M) y (rankCost M y) := by
  intro G h
  have hle : rankCost M y ≤
      finrank ℝ ((table M).prod G).range - finrank ℝ (table M).range :=
    Nat.sInf_le (s := costs M y) ⟨G,fun j => score_signs (h j),rfl⟩
  rw [stacked, Nat.add_sub_cancel_left] at hle
  exact hle.trans (Submodule.finrank_mono (Submodule.map_mono (real_kernel M ht)))

end Certificate