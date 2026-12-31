import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel
noncomputable section

variable {𝕜 I E F : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]

theorem paired_span_inner (u : I → E) (v : I → F)
    (hk : ∀ s t, inner 𝕜 (u s) (u t) = inner 𝕜 (v s) (v t))
    {x y : E × F} (hx : x ∈ Submodule.span 𝕜 (range fun i => (u i,v i)))
    (hy : y ∈ Submodule.span 𝕜 (range fun i => (u i,v i))) :
    inner 𝕜 x.1 y.1 = inner 𝕜 x.2 y.2 := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨t,rfl⟩ := hb
      exact hk s t
    | zero => simp
    | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,ha,hb]
    | smul r b _ hb => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,hb]
  | zero => simp
  | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,ha,hb]
  | smul r b _ hb => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,hb]

/-- Extend a matching inner product kernel on a total family by closing
    the graph of the finite linear combinations of paired generators. -/
theorem kernel_isometry [CompleteSpace E] [CompleteSpace F] (u : I → E) (v : I → F)
    (hu : (Submodule.span 𝕜 (range u)).topologicalClosure = ⊤)
    (hk : ∀ s t, inner 𝕜 (u s) (u t) = inner 𝕜 (v s) (v t)) :
    ∃ U : E →ₗᵢ[𝕜] F, ∀ i, U (u i) = v i := by
  let S := Submodule.span 𝕜 (range fun i => (u i,v i))
  let W := S.topologicalClosure
  have hn : (S : Set (E × F)) ⊆ {p | ‖p.1‖ = ‖p.2‖} := by
    intro x hx
    have he := congrArg RCLike.re (paired_span_inner u v hk hx hx)
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  have hd (x : W) : ‖x.val.1‖ = ‖x.val.2‖ :=
    closure_minimal hn (isClosed_eq continuous_fst.norm continuous_snd.norm) x.property
  let A : W →ₗᵢ[𝕜] E := {
    toLinearMap := (LinearMap.fst 𝕜 E F).comp W.subtype
    norm_map' := fun x => by
      change ‖x.val.1‖ = ‖x.val‖
      rw [Prod.norm_def,hd,max_self] }
  let B : W →ₗᵢ[𝕜] F := {
    toLinearMap := (LinearMap.snd 𝕜 E F).comp W.subtype
    norm_map' := fun x => by
      change ‖x.val.2‖ = ‖x.val‖
      rw [Prod.norm_def,hd,max_self] }
  have hw (i : I) : (u i,v i) ∈ W :=
    S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i))
  let _ : CompleteSpace W := S.isClosed_topologicalClosure.completeSpace_coe
  have hc : IsClosed (A.toLinearMap.range : Set E) :=
    A.isometry.isClosedEmbedding.isClosed_range
  have hsub : Submodule.span 𝕜 (range u) ≤ A.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hw i⟩,rfl⟩
  have hr := Submodule.topologicalClosure_minimal _ hsub hc
  rw [hu] at hr
  have ha : Function.Surjective A :=
    fun x => hr (show x ∈ (⊤ : Submodule 𝕜 E) from trivial)
  let e := LinearIsometryEquiv.ofSurjective A ha
  refine ⟨B.comp e.symm.toLinearIsometry,fun i => ?_⟩
  change B (e.symm (e ⟨(u i,v i),hw i⟩)) = v i
  rw [e.symm_apply_apply]
  rfl

end
end V8.RealModel
