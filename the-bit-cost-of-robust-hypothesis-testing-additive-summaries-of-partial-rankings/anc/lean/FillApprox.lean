import MultiGap
open Finset Module Filter Topology
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {J I K : Type} [Fintype J] [Fintype I] {D : Instance I E K}


omit [Fintype E] in
/-- Simultaneous scalar approximation preserves all rational homogeneous
relations among the coordinates, including incidence and support equations. -/
theorem scalar_approx (x : Vec E) {U : Set (Vec E)} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ q : ℝ →ₗ[ℚ] ℚ, ratVec (fun e => q (x e)) ∈ U := by
  let B := Basis.ofVectorSpace ℚ ℝ
  let L (f : ↥(Basis.ofVectorSpaceIndex ℚ ℝ) → ℝ) : Vec E :=
    fun e => B.constr ℚ f (x e)
  have hc : Continuous L := by
    apply continuous_pi
    intro e
    simp only [L,Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    fun_prop
  have he : L (fun i => B i) = x := by
    ext e
    exact LinearMap.congr_fun (B.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)) (x e)
  have hd := DenseRange.piMap (fun _ : ↥(Basis.ofVectorSpaceIndex ℚ ℝ) =>
    (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q:ℝ))))
  obtain ⟨q,hq⟩ := hd.exists_mem_open (hu.preimage hc) ⟨_,show L _ ∈ U by rw [he];exact hx⟩
  refine ⟨B.constr ℚ q,?_⟩
  have hf : ratVec (fun e => B.constr ℚ q (x e)) =
      L (Pi.map (fun _ => fun r : ℚ => (r:ℝ)) q) := by
    ext e
    simp [L,ratVec,Basis.constr_apply,Finsupp.sum,Rat.smul_def,Pi.map]
  rw [hf];exact hq

theorem incidence_approx {V : Type} (l r : E → V) (o : V) {x : Vec E}
    (hx : x ∈ (incidence l r o).ker) (q : ℝ →ₗ[ℚ] ℚ) :
    ratVec (fun e => q (x e)) ∈ (incidence l r o).ker := by
  apply LinearMap.mem_ker.mpr
  ext v
  have hh := congrArg q (congrFun (LinearMap.mem_ker.mp hx) v)
  simp only [incidence,LinearMap.pi_apply,pair_eq,Pi.zero_apply,map_sum,map_zero] at hh ⊢
  conv_rhs => rw [← Rat.cast_zero,← hh,Rat.cast_sum]
  apply sum_congr rfl;intro e _
  by_cases h : l e = v.val <;> by_cases h' : r e = v.val <;> simp [ratVec,h,h']

theorem fill_approx {V : Type} (l r : E → V) (o : V) (hw : D.W = (incidence l r o).ker)
    {i : I} {x : Vec E} (hx : fillable D.y D.W i x)
    {U : Set (Vec E)} (hu : IsOpen U) (h : x ∈ U) :
    ∃ z : E → ℚ, fillable D.y D.W i (ratVec z) ∧ ratVec z ∈ U := by
  have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ U :=
    hc.continuousAt (hu.mem_nhds (show (1:ℝ) • x ∈ U by simpa))
  obtain ⟨c,hl,hc0,hcU⟩ := ((frequently_lt_nhds (1:ℝ)).and_eventually
    ((lt_mem_nhds (show (0:ℝ)<1 by norm_num)).and hn)).exists
  let T : Set (Vec E) := {y | ∀ e, |y e| < 1}
  have ht : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact eventually_all.mpr (fun e => (continuous_apply e).abs.continuousAt.eventually
      (gt_mem_nhds (hy e)))
  have hb : c • x ∈ T := by
    intro e
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc0]
    exact (mul_le_of_le_one_right hc0.le (hx.2 e).1).trans_lt hl
  obtain ⟨q,hq,hq'⟩ := scalar_approx (c • x) (ht.inter hu) ⟨hb,hcU⟩
  refine ⟨_,⟨?_,fun e => ⟨(hq e).le,fun he => ?_⟩⟩,hq'⟩
  · rw [hw]
    exact incidence_approx l r o (hw ▸ D.W.smul_mem c hx.1) q
  · simp [ratVec,(hx.2 e).2 he]

#print axioms scalar_approx
#print axioms fill_approx
end Wd
end Certificate