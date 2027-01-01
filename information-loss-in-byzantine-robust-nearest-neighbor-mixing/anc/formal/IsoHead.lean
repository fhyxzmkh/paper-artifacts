import IsoBlocks
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I]

def twin (P : ℕ) (D : Sq I) (a b : ℝ) :=
  extendSq P (extendSq P D (b/Real.sqrt P)) (a/Real.sqrt P)

lemma twin_energy (P : ℕ) (p : 0 < P) (D F : Sq I) (a b c d : ℝ) :
    energy (twin P D a b - twin P F c d) =
    energy (D-F)+(b-d)^2+(a-c)^2 := by
  have h : 0 < (P:ℝ) := by exact_mod_cast p
  unfold twin
  rw [extend_sub,extend_sub,extend_energy,extend_energy,←sub_div,←sub_div,
    div_pow,div_pow,Real.sq_sqrt h.le,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']

lemma twin_nuclear (P : ℕ) (p : 0 < P) (D F : Sq I) (a b c d : ℝ) :
    nuclear (twin P D a b - twin P F c d) =
    nuclear (D-F)+(|b-d|+|a-c|)*Real.sqrt P := by
  have h : 0 < (P:ℝ) := by exact_mod_cast p
  have e (x : ℝ) : |x/Real.sqrt P| * P = |x| * Real.sqrt P := by
    rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr h)]
    field_simp
    rw [Real.sq_sqrt h.le]
  unfold twin
  rw [extend_sub,extend_sub,best_unique (extend_best _ _ _),best_unique (extend_best _ _ _),
    ←sub_div,←sub_div,e,e]
  ring

theorem twin_action (P : ℕ) (p : 0 < P) (D : Sq I) (a b : ℝ)
    (ha : 0 < a) (hb : a ≤ b) :
    pair_loss (twin P D a (b-a)) (twin P D (-a) (b-a))
      (b*Real.sqrt P + nuclear D) (a*Real.sqrt P/(b*Real.sqrt P + nuclear D)) := by
  have h : 0 < (P:ℝ) := by exact_mod_cast p
  have e (x : ℝ) : x/Real.sqrt P * P = x * Real.sqrt P := by
    field_simp
    rw [Real.sq_sqrt h.le]
  have g := extend_best P D ((b-a)/Real.sqrt P)
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hb) (by positivity)),e] at g
  have pb := ha.trans_le hb
  have nb : 0 ≤ nuclear D := (best_exists D).choose_spec.1
  have z : nuclear D+(b-a)*Real.sqrt P+a/Real.sqrt P*Fintype.card (Fin P) =
      b*Real.sqrt P+nuclear D := by rw [Fintype.card_fin,e]; ring
  have q := exact_pair (J:=Fin P) _ _ (a/Real.sqrt P) g (by positivity)
    (by rw [z]; positivity)
  rw [z,Fintype.card_fin,e,mul_one,mul_neg_one,←neg_div] at q
  exact q

variable {ι : Type} [DecidableEq ι]
def doubleX (P : ℕ) (U : Finset ι) (T : ι → Sq I) (a b s : ℝ) (i : ι) :=
  twin P (T i) (s*sig U a b i) (if i ∈ U then a else b-a)

theorem double_cross (P : ℕ) (U : Finset ι) (T : ι → Sq I) (a b : ℝ) (i j : ι) :
    (doubleX P U T a b 1 i)ᵀ * doubleX P U T a b 1 j =
    (doubleX P U T a b (-1) i)ᵀ * doubleX P U T a b (-1) j := by
  simp only [doubleX,twin,extend_cross,one_mul,neg_one_mul,neg_div,neg_mul_neg]

omit [Fintype I] in
theorem double_cancel (P : ℕ) (U S : Finset ι) (T : ι → Sq I) (a b : ℝ)
    (inc : U ⊆ S) (bal : (S.card:ℝ)*a = U.card*b) :
    center S (doubleX P U T a b 1) = center S (doubleX P U T a b (-1)) := by
  unfold doubleX twin
  simp only [extend_center,←sum_div,←mul_sum,cancel U S a b inc bal,mul_zero]

omit [Fintype I] in
theorem double_mean (P : ℕ) (U H : Finset ι) (T : ι → Sq I) (a b s : ℝ)
    (dis : ∀ i ∈ H, i ∉ U) (ph : 0 < (H.card:ℝ)) :
    center H (doubleX P U T a b s) = twin P (center H T) (s*a) (b-a) := by
  have e (i : ι) (hi : i ∈ H) :
      doubleX P U T a b s i = twin P (T i) (s*a) (b-a) := by simp [doubleX,sig,dis i hi]
  have g : center H (doubleX P U T a b s) = center H (fun i => twin P (T i) (s*a) (b-a)) :=
    congrArg (fun A => (H.card:ℝ)⁻¹ • A) (sum_congr rfl e)
  rw [g]
  unfold twin
  rw [extend_center,extend_center,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    inv_mul_cancel_left₀ ph.ne',inv_mul_cancel_left₀ ph.ne']
end NNM
