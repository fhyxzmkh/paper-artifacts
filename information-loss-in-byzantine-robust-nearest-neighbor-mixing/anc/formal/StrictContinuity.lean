import StrictPath
open Filter Topology Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma jitter_zero (v : ι → ℝ) : jitter v 0 = v := by ext; simp [jitter]

theorem path_order (P : ℕ) (U : Finset ι) (a b : ℝ) (v : ι → ℝ) :
    let d := fun t => panelDist (gang P U a b (jitter v t) 1)
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k, d 0 i j < d 0 i k → d t i j < d t i k := by
  intro d
  simp only [eventually_all]
  intro i j k h
  exact (path_cont P U a b 1 v i j).continuousWithinAt.eventually_lt
    (path_cont P U a b 1 v i k).continuousWithinAt h

theorem path_moments (P : ℕ) (U H : Finset ι) (a b s : ℝ) (v : ι → ℝ) :
    Continuous (fun t => pairSum H (gang P U a b (jitter v t) s)) ∧
    Continuous (fun t => devSum H (gang P U a b (jitter v t) s)) := by
  constructor
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      path_cont P U a b s v i j
  unfold devSum
  simp only [slab_center,gang,slab_sub,slab_energy,jitter]
  fun_prop

theorem path_eq (P : ℕ) (U : Finset ι) (a b : ℝ) (v : ι → ℝ) :
    panelDist (gang P U a b v 1) = panelDist (gang P U a b v (-1)) := by
  funext i j
  simp only [panelDist,gang,slab_sub,slab_energy,←mul_sub,mul_pow]
  norm_num
end NNM
