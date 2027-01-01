import Ratio
import Gram
import Tangent
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def possible (X : ι → E) (W : ι → ι → ℝ) (w : ι → ℝ) : Set E :=
  {T | ∃ Y : ι → E, SameGram X Y ∧ (∀ i, combine (W i) Y = combine (W i) X) ∧
      combine w Y = T}

theorem gram_pair (X : ι → E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1) (D Z : E)
    (proj : ∀ i, ⟪combine w X-D,combine (W i) X⟫ = 0)
    (hidden : ∀ i, ⟪Z,combine (W i) X⟫ = 0)
    (perp : ⟪D,Z⟫ = 0) (mass : ‖D‖^2+‖Z‖^2=1) :
    D+Z ∈ possible X W w ∧ D-Z ∈ possible X W w := by
  constructor
  · apply (gram_fiber X W w _).mpr
    constructor
    · rw [one]
      have h := norm_add_sq_real D Z
      nlinarith [norm_nonneg (D+Z)]
    · intro i
      rw [← sub_sub,inner_sub_left,proj,hidden,sub_self]
  · apply (gram_fiber X W w _).mpr
    constructor
    · rw [one]
      have h := norm_sub_sq_real D Z
      nlinarith [norm_nonneg (D-Z)]
    · intro i
      rw [show combine w X-(D-Z) = combine w X-D+Z by abel,inner_add_left,proj,hidden,add_zero]

-- The spectral input to the moment inequality consists only of the
-- aligned singular data at each feasible barycenter.
def Aligned (n : ℕ) (N F : E → ℝ) (D : E) : Prop :=
  ∃ (d : Fin n → ℝ) (τ : ℝ) (B : E), 0 < τ ∧
    (∑ i, (max (d i) τ)^2) = 1 ∧
    N B = (∑ i, excess (d i) τ) ∧
    ‖B‖^2 = (∑ i, excess (d i) τ ^ 2) ∧
    ⟪B,D⟫ = -(∑ i, excess (d i) τ*d i) ∧
    F D = ∑ i, max (d i) τ

-- A unit-norm barycenter of unit vectors requires all atoms with positive mass
-- to coincide. This covers zero fill level at a rank-deficient boundary.
lemma unit_law {κ : Type} [Fintype κ] (p : κ → ℝ) (x : κ → E) (N : E → ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (unit : ∀ i, ‖x i‖ = 1)
    (D : E) (defD : D = ∑ i, p i • x i) (hd : ‖D‖ = 1) :
    (∑ i, p i*N (x i)) = N D := by
  have nz (i : κ) : 0 ≤ p i * (1-⟪D,x i⟫) := by
    apply mul_nonneg (hp i)
    apply sub_nonneg.mpr
    simpa [hd,unit] using real_inner_le_norm D (x i)
  have dot : (∑ i, p i*⟪D,x i⟫) = 1 := by
    have eq : ⟪D,∑ i, p i • x i⟫ = 1 := by
      rw [←defD,real_inner_self_eq_norm_sq,hd,one_pow]
    simpa only [inner_sum,real_inner_smul_right] using eq
  have total : ∑ i, p i * (1-⟪D,x i⟫) = 0 := by
    simp only [mul_sub,mul_one,sum_sub_distrib,sp,dot,sub_self]
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => nz i)).mp total
  calc
    _ = ∑ i, p i*N D := by
      apply sum_congr rfl
      intro i hi
      rcases mul_eq_zero.mp (h i hi) with e|e
      · rw [e,zero_mul,zero_mul]
      · have a := norm_sub_sq_real D (x i)
        rw [hd,unit] at a
        have eq : D = x i := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
        rw [←eq]
    _ = _ := by rw [←sum_mul,sp,one_mul]

-- A conditional game theorem. Inputs left to the matrix instantiation:
-- support duality, aligned data, compactness and a complementary block
-- at a minimizing D. No game value or bound on laws is an assumption.
theorem gram_game (X : ι → E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1)
    (n : ℕ) (A : Set E) (N F : E → ℝ) (t : ℝ) (nt : 0 ≤ t)
    (pos : ∀ x ∈ possible X W w, 0 < N x)
    (hom : ∀ (r : ℝ), 0 < r → ∀ x, N (r • x) = r*N x)
    (kx : IsCompact (convexHull ℝ (normalized (possible X W w) N)))
    (ha : A.Nonempty) (ca : Convex ℝ A) (ka : IsCompact A)
    (radius : ∀ a ∈ A, ‖a‖^2 ≤ (n:ℝ)) (neg : ∀ a ∈ A, -a ∈ A)
    (cap : ∀ x, ∀ a ∈ A, ⟪x,a⟫ ≤ N x)
    (attain : ∀ x, ∃ a ∈ A, ⟪x,a⟫ = N x)
    (data : ∀ d ∈ convexHull ℝ (possible X W w), (‖d‖ = 1 ∧ F d = N d) ∨ Aligned n N F d)
    (least : ∀ d ∈ convexHull ℝ (possible X W w), t*F d ≤ N d)
    (D Z : E) (opt : N D = t * F D)
    (proj : ∀ i, ⟪combine w X-D,combine (W i) X⟫ = 0)
    (hidden : ∀ i, ⟪Z,combine (W i) X⟫ = 0)
    (perp : ⟪D,Z⟫ = 0) (mass : ‖D‖^2+‖Z‖^2=1)
    (plus : N (D+Z) = F D) (minus : N (D-Z) = F D) :
    D+Z ∈ possible X W w ∧ D-Z ∈ possible X W w ∧
    (∃ a ∈ A, ∀ x ∈ possible X W w, t ≤ ⟪x,a⟫ / N x) ∧
    (∀ b ∈ A, min (⟪D+Z,b⟫ / N (D+Z)) (⟪D-Z,b⟫ / N (D-Z)) ≤ t) := by
  obtain ⟨u,v⟩ := gram_pair X W w one D Z proj hidden perp mass
  refine ⟨u,v,minimax_ratio _ A N t pos nt hom kx ha ca ka cap attain F ?_
    D _ _ u v (by module) plus minus opt⟩
  intro κ fi p x hp sp hx
  have d : ∑ i, p i • x i ∈ convexHull ℝ (possible X W w) :=
    mem_convexHull_iff_exists_fintype.mpr ⟨κ,fi,p,x,hp,sp,hx,rfl⟩
  refine ⟨?_,least _ d⟩
  have unit (i : κ) : ‖x i‖ = 1 :=
    ((gram_fiber X W w (x i)).mp (hx i)).1.symm.trans one
  rcases data _ d with ⟨hd,e⟩|⟨s,τ,B,hτ,budget,nuc,fro,dot,fval⟩
  · rw [e,unit_law p x N hp sp unit _ rfl hd]
  rw [fval]
  exact moment_fill A N (by simpa using radius) neg cap attain p x hp sp unit s τ hτ budget B nuc fro dot

end NNM
