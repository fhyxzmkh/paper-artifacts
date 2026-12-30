import Weighted
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper Filter Topology
namespace Comparison

structure Profile {T : ℕ} (g : LinearRow T) (n : ℕ) (R : ℝ) where
  P : Row T → ℝ
  p : Row T → ℝ
  a : Row T → ℝ
  z : Row T → ℝ
  X : Row T → ℝ
  d : ℝ
  c : ℝ
  hc : 1 ≤ c
  hP : ∀ i, 0 ≤ P i
  hp : ∀ i, 0 < p i
  hR : ∀ i, 1 ≤ R*p i
  hb : ∀ i, g.base.weight i = P i * p i
  hz : ∀ i, a i + z i = c * Real.sqrt n * p i * g.v i
  hx : ∀ i, |p i-1| + 2*|g.v i| ≤ d + X i

namespace Profile
variable {t N : ℕ} {g : LinearRow t} {R : ℝ}
variable (f : Profile g N R)
def reference := sqMean f.P f.a
def error := sqMean f.P f.z
def mixed := sqMean f.P (fun i => f.a i ^ 2) * sqMean f.P f.X
def bound := 2*R*f.error + 4*R*Real.sqrt (f.reference * f.error) +
  (1+R*f.d)*f.reference + R*Real.sqrt f.mixed

lemma finite : (N:ℝ)*g.energy ≤ f.bound := by
  have he : 0 ≤ g.energy := add_nonneg (g.moment_nonneg 2)
    (mul_nonneg (by norm_num) (g.moment_nonneg 3))
  have hc : 1 ≤ f.c ^ 2 := by nlinarith [f.hc]
  apply le_trans _ (change_base g N f.P f.p f.a f.z f.X R f.d f.c f.hP f.hp f.hR f.hb f.hz f.hx)
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hc

variable {T n : ℕ → ℕ} {G : ∀ j, LinearRow (T j)}
lemma limit (D : ∀ j, Profile (G j) (n j) R) {U : ℝ}
    (hu : Tendsto (fun j => (D j).reference) atTop (𝓝 U))
    (he : Tendsto (fun j => (D j).error) atTop (𝓝 0))
    (hm : Tendsto (fun j => (D j).mixed) atTop (𝓝 0))
    (hd : Tendsto (fun j => (D j).d) atTop (𝓝 0)) :
    Tendsto (fun j => (D j).bound) atTop (𝓝 U) := by
  have h := (((he.const_mul (2*R)).add ((hu.mul he).sqrt.const_mul (4*R))).add
    (((hd.const_mul R).const_add 1).mul hu)).add (hm.sqrt.const_mul R)
  simpa only [bound,mul_zero,Real.sqrt_zero,add_zero,zero_add,one_mul] using h
end Profile

variable {T n : ℕ → ℕ} {Q : ∀ j, Channel (T j)} {s : ℕ → ℝ}
    {ε γ A B : ℝ}

/-- Use the proxy before reweighting. No convergence assumption on its
actual Fisher information, likelihoods, or minimax risks. -/
theorem from_profiles
    (H : ∀ δ : ℝ, 0 < δ → ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      ∃ (b : ℕ → ℕ) (r : ℕ → ℝ) (D : ∀ j, Model (Q (a (b j))) (r j))
        (F : ∀ j, Profile (D j).g (n (a (b j))) (Real.exp ε)) (L U e : ℝ),
        Tendsto b atTop atTop ∧ A-δ < L ∧ U < (B+δ)^2 ∧ e < δ ∧
        (∀ᶠ j in atTop, L ≤ s (a (b j))*r j^2) ∧
        Tendsto (fun j => (F j).reference) atTop (𝓝 U) ∧
        Tendsto (fun j => (F j).error) atTop (𝓝 0) ∧
        Tendsto (fun j => (F j).mixed) atTop (𝓝 0) ∧
        Tendsto (fun j => (F j).d) atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, (D j).delta (n (a (b j))) ((Real.exp ε)⁻¹/2*γ) ≤ e)) :
    attainable n Q s ε γ A B := by
  intro δ hd
  by_contra hf
  obtain ⟨a,ha,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  obtain ⟨b,r,D,F,L,U,e,_,hl,hu,he,hr,h0,h1,h2,h3,hgap⟩ := H δ hd a ha
  have h := Profile.limit F h0 h1 h2 h3
  obtain ⟨j,hj,hdj,hc⟩ := (hr.and (hgap.and (h.eventually (gt_mem_nhds hu)))).exists
  exact hbad (b j) ⟨r j,D j,hl.le.trans hj,(F j).finite.trans hc.le,hdj.trans he.le⟩

#print axioms from_profiles
end Comparison
