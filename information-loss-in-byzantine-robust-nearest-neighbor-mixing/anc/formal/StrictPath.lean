import StrictSlope
open Filter Topology Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jitter (v : ι → ℝ) (t : ℝ) (i : ι) := v i + t * 2^(Fintype.equivFin ι i).val

def strictPanel {P : ℕ} (X : ι → Panel P) :=
  ∀ i j k, j ≠ k → panelDist X i j ≠ panelDist X i k

lemma path_energy (P : ℕ) (U : Finset ι) (a b s : ℝ) (v : ι → ℝ) (t : ℝ) (i j : ι) :
    energy (gang P U a b (jitter v t) s i - gang P U a b (jitter v t) s j) =
      P*(s*sig U a b i-s*sig U a b j)^2 +
        (jitter v t i - jitter v t j)^2 := by rw [gang,gang,slab_sub,slab_energy]

theorem strict_path (P : ℕ) (U : Finset ι) (a b s : ℝ) (v : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), strictPanel (gang P U a b (jitter v t) s) := by
  unfold strictPanel
  simp only [eventually_all]
  intro i j k
  intro h
  let r l := (2:ℝ)^(Fintype.equivFin ι l).val
  let x l := s*sig U a b i-s*sig U a b l
  have ne : (r i-r j)^2 ≠ (r i-r k)^2 :=
    slope_ne _ _ _ (fun e => h ((Fintype.equivFin ι).injective (Fin.ext e)))
  have g := eventually_quad _ (2*((v i-v j)*(r i-r j)-(v i-v k)*(r i-r k)))
    (P*(x j)^2+(v i-v j)^2-(P*(x k)^2+(v i-v k)^2)) (sub_ne_zero.mpr ne)
  filter_upwards [g] with t ht
  intro eq
  apply ht
  unfold panelDist at eq
  rw [path_energy,path_energy] at eq
  have e := (Real.sqrt_inj (by positivity) (by positivity)).mp eq
  unfold jitter at e
  unfold r x
  linear_combination e

theorem path_cont (P : ℕ) (U : Finset ι) (a b s : ℝ) (v : ι → ℝ) (i j : ι) :
    Continuous fun t => panelDist (gang P U a b (jitter v t) s) i j := by
  simp only [panelDist,path_energy,jitter]
  fun_prop
end NNM
