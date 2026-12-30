import RatesCore

set_option autoImplicit false
noncomputable section
open Paper Sprint
namespace Preprint.Signed

variable {n T : ℕ}

def liftOne (k : Fin (n+1)) : ℤ := 2*(k.val:ℤ)-n
def liftSum (k : Counts n T) := fun i => liftOne (k i)

theorem inj : Function.Injective (liftOne (n:=n)) := by
  intro a b h
  unfold liftOne at h
  apply Fin.ext
  omega

theorem vectorInj : Function.Injective (liftSum (n:=n) (T:=T)) := by
  intro a b h
  exact funext (fun i => inj (congrFun h i))

theorem observed (x : Paper.Matrix n T) : signSums x = liftSum (counts x) :=
  funext (signSums_eq_countPos x)

abbrev Vector (T : ℕ) := Fin T → ℤ
def pmf (Q : Channel T) (x : Paper.Matrix n T) (s : Vector T) :=
  ∑ y, if signSums y = s then outputWeight Q x y else 0

theorem onImage (Q : Channel T) (x : Paper.Matrix n T) (k : Counts n T) :
    pmf Q x (liftSum k) = releaseMass Q x k := by
  simp only [pmf,releaseMass,observed,vectorInj.eq_iff]

def leakage (Q : Channel T) (n : ℕ) :=
  sSup {v | ∃ x y : Paper.Matrix n T, signSums x = signSums y ∧
    v = (∑' s, |pmf Q x s - pmf Q y s|)/2}

theorem tv (Q : Channel T) (x y : Paper.Matrix n T) :
    (∑' s, |pmf Q x s - pmf Q y s|)/2 = TV (releaseMass Q x) (releaseMass Q y) := by
  classical
  rw [tsum_eq_sum (s:=Finset.univ.image (liftSum (T:=T) (n:=n))) (by
    intro s hs
    have h (w : Paper.Matrix n T) : signSums w ≠ s := by
      rw [observed]
      exact fun e => hs (Finset.mem_image.mpr ⟨_, Finset.mem_univ _,e⟩)
    simp [pmf,h]),Finset.sum_image vectorInj.injOn]
  simp only [TV,onImage]

theorem leakage_eq (Q : Channel T) (n : ℕ) : leakage Q n = D Q n := by
  simp only [leakage,D,sameTotalsTV,tv,signSums_eq_iff_counts_eq]

def risk (Q : Channel T) (x : Paper.Matrix n T) (t : Fin T) (d : Vector T → ℝ) :=
  ∑ y, outputWeight Q x y * (d (signSums y) - fractionPos x t)^2

def joint (n : ℕ) (Q : Channel T) :=
  ⨅ d : Fin T → Vector T → ℝ, ⨆ t, ⨆ x : Paper.Matrix n T, risk Q x t (d t)

def coord (n : ℕ) (Q : Channel T) :=
  ⨅ d : Fin T → ℤ → ℝ, ⨆ t, ⨆ x : Paper.Matrix n T, risk Q x t (fun s => d t (s t))

theorem pull (Q : Channel T) (x : Paper.Matrix n T) (t : Fin T) (d : Vector T → ℝ) :
    risk Q x t d = loss Q x t (fun k => d (liftSum k)) := by
  simp only [risk,loss,expect_eq_sum_outputWeight,observed]

theorem allDecoders {α β : Type} [Nonempty α] (e : α → β) (he : Function.Injective e)
    (g : (Fin T → α → ℝ) → ℝ) :
    (⨅ d : Fin T → β → ℝ, g (fun t a => d t (e a))) = ⨅ d, g d := by
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨fun t a => d t (e a),rfl⟩
  · rintro ⟨d,rfl⟩
    exact ⟨fun t b => d t (Function.invFun e b),by simp [Function.leftInverse_invFun he _]⟩

theorem joint_eq (Q : Channel T) (n : ℕ) : joint n Q = jointRisk n Q := by
  simp only [joint,pull]
  exact allDecoders liftSum vectorInj
    (fun d : JointDecoder n T => ⨆ t, ⨆ x : Paper.Matrix n T, loss Q x t (d t))

theorem coord_eq (Q : Channel T) (n : ℕ) : coord n Q = coordinateRisk n Q := by
  simp only [coord,pull]
  exact allDecoders liftOne inj
    (fun d : CoordinateDecoder n T => ⨆ t, ⨆ x : Paper.Matrix n T, loss Q x t (fun k => d t (k t)))

def feasible (Q : Channel T) (n : ℕ) (ε δ : ℝ) :=
  PureLDP Q ε ∧ (∃ μ, Calibrated Q μ) ∧ leakage Q n ≤ δ
def full (n T : ℕ) (ε γ δ : ℝ) :=
  sInf (joint n '' {Q : Channel T | feasible Q n ε δ ∧ Faces Q γ})
def separate (n T : ℕ) (ε δ : ℝ) :=
  sInf (coord n '' {Q : Channel T | feasible Q n ε δ})

theorem minimax {ε γ : ℝ} (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, 8 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        c * rateTarget n T δ ≤ full n T ε γ δ ∧
        c * rateTarget n T δ ≤ separate n T ε δ ∧
        ∃ q : MaskLaw T, feasible q.channel n ε δ ∧ Faces q.channel γ ∧ Dfb q n ≤ δ ∧
          full n T ε γ δ ≤ joint n q.channel ∧
          separate n T ε δ ≤ coord n q.channel ∧
          joint n q.channel ≤ coord n q.channel ∧
          coord n q.channel ≤ C * rateTarget n T δ := by
  have j : ∀ n T, @joint T n = @jointRisk T n := fun n _ => funext (fun Q => joint_eq Q n)
  have u : ∀ n T, @coord T n = @coordinateRisk T n := fun n _ => funext (fun Q => coord_eq Q n)
  have v {T : ℕ} (Q : Channel T) (n : ℕ) (δ : ℝ) :
      feasible Q n ε δ ∧ Faces Q γ ↔ FaceRate.valid Q n ε γ δ := by
    simp only [feasible,leakage_eq,FaceRate.valid]
    tauto
  have a (n T : ℕ) (δ : ℝ) : full n T ε γ δ = FaceRate.optimum n T ε γ δ := by
    simp only [full,j,v,FaceRate.optimum]
  have b (n T : ℕ) (δ : ℝ) : separate n T ε δ = optimalCoordinateRisk n T ε δ := by
    simp only [separate,u,feasible,leakage_eq,optimalCoordinateRisk,admissibleChannels]
  simp only [a,b,j,u]
  obtain ⟨c,C,hc,hC,N,hN,h⟩ := CorePaper.uniform_rates he hg hg'
  refine ⟨c,C,hc,hC,N,hN,?_⟩
  intro n T hn ht δ hd hd'
  obtain ⟨hl,hl',q,hq,hu⟩ := h n T hn ht δ hd hd'
  exact ⟨hl,hl',q,((v _ _ _).mpr hq).1,((v _ _ _).mpr hq).2,hu⟩
end Preprint.Signed
