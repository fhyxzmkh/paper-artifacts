import SymGame
import Average
import CapPair
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem concrete_game (hn : 0 < n) (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1) (S : Submodule ℝ E)
    (width : finrank ℝ S + n ≤ finrank ℝ E)
    (obs : ∀ i j, (combine (W i) X) j ∈ S)
    (kx : IsCompact (convexHull ℝ (normalized (possible X W w) reward))) :
    ∃ D : Rows n E, ‖D‖ ≤ 1 ∧ (∀ i, D i ∈ S) ∧
      (∀ i, ⟪combine w X-D,combine (W i) X⟫ = 0) ∧ 0 < water hn D ∧
      (∀ Y : Rows n E, ‖Y‖ ≤ 1 → (∀ i, Y i ∈ S) →
        (∀ i, ⟪combine w X-Y,combine (W i) X⟫ = 0) →
        reward D / water hn D ≤ reward Y / water hn Y) ∧
      (∃ a ∈ actions n E, ∀ x ∈ possible X W w, reward D / water hn D ≤ ⟪x,a⟫ / reward x) ∧
      ∃ Z : Rows n E, D+Z ∈ possible X W w ∧ D-Z ∈ possible X W w ∧
        reward (D+Z) = water hn D ∧ reward (D-Z) = water hn D ∧
        ∀ b ∈ actions n E, (⟪D+Z,b⟫/reward (D+Z) + ⟪D-Z,b⟫/reward (D-Z))/2 ≤
          reward D / water hn D := by
  have h : combine w X ∈ possible X W w := (gram_fiber X W w _).mpr ⟨rfl,by simp⟩
  have ne : (normalized (possible X W w) reward).Nonempty := ⟨_,_,h,rfl⟩
  have stab : ∀ x ∈ normalized (possible X W w) reward,
      mirror S x ∈ normalized (possible X W w) reward := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mirror_possible S X W w obs x hx,by simp only [mirror_reward,map_smul]⟩
  obtain ⟨d,hd,fix,a,ha,pay⟩ := sym_game S _ ne kx stab
  have pos := fiber_pos X W w one
  obtain ⟨κ,fi,p,x,hp,sp,hx,e⟩ := (reweight _ reward pos d).mp hd
  let D := ∑ i, p i • x i
  let z := ∑ i, p i * reward (x i)
  have pz : 0 < z := total_pos p _ hp (fun i => pos _ (hx i)) sp
  have defD : D = z • d := by rw [←e]; exact (smul_inv_smul₀ pz.ne' D).symm
  have din (i : Fin n) : D i ∈ S := by
    have g : mirror S D = D := by rw [defD,map_smul,fix]
    exact (S.reflection_eq_self_iff _).mp (congrArg (fun Y : Rows n E => Y i) g)
  have proj (j : ι) : ⟪combine w X-D,combine (W j) X⟫ = 0 :=
    law_proj p x sp _ _ (fun i => ((gram_fiber X W w _).mp (hx i)).2 j)
  obtain ⟨m,bound⟩ := avg_water hn p x hp sp
    (fun i => ((gram_fiber X W w _).mp (hx i)).1.symm.trans one)
  have low (y : Rows n E) (hy : y ∈ possible X W w) : reward d ≤ ⟪y,a⟫ / reward y := by
    have g := pay _ ⟨y,hy,rfl⟩
    rwa [real_inner_smul_left,←div_eq_inv_mul] at g
  have upper := cap_pair hn X W w one S width obs a ha _ low
  obtain ⟨pw,_,pair⟩ := upper D m din proj
  have nd : 0 ≤ reward d := by simpa using reward_cap d 0 act_zero
  have val : reward D / water hn D ≤ reward d := by
    apply (div_le_iff₀ pw).mpr
    calc
      _ = reward d * z := by rw [defD,reward_hom _ pz,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left bound nd
  refine ⟨D,m,din,proj,pw,?_,⟨a,ha,fun y hy => val.trans (low y hy)⟩,pair⟩
  intro Y my sy py
  obtain ⟨pY,lY,_⟩ := upper Y my sy py
  exact val.trans ((le_div_iff₀ pY).mpr lY)
end NNM
