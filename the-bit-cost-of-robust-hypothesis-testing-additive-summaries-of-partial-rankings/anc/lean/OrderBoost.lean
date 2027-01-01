import OrderRecursion
import OrderTrim
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Certificate

theorem lam_pos : 0 < lam := Real.sqrt_pos_of_pos (by positivity)

theorem choose_pos {f : ℝ → ℝ} (hf : Continuous f) {y : ℝ} (hy : y < f 0) :
    ∃ t, 0 < t ∧ t < 1/2 ∧ y < f t := by
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), y < f x :=
    (hf.continuousAt.eventually_const_lt hy).filter_mono nhdsWithin_le_nhds
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (h0.and
    (((eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds).and h)).exists

structure Setup (b c : ℝ) where
  g : ℝ
  δ : ℝ
  T : ℝ
  R : ℝ
  t : ℝ
  p : ℝ
  q : ℝ
  hg : 0 < g
  hd : 0 < δ
  hd' : δ ≤ 1/2
  hT : 0 < T
  hR : 0 < R
  ht : 0 < t
  hp : 0 < p
  hq : 0 < q
  group : g^2*(1+δ) ≤ 4*b^2
  penalty : 12*g*T ≤ δ^2*p
  cutoff : 9*(c*T) ≤ R*t^2
  gap : 4*(c*T)+3 < 2*lam*(T-18*(c*T)*t) +
    g*(T-18*(c*T)*t-3*R*q) - 3*p*q^4

theorem setup_exists {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : c < (lam+b)/2) :
    Nonempty (Setup b c) := by
  obtain ⟨g,hg',hg''⟩ := exists_between (show max 0 (4*c-2*lam) < 2*b by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hg,hg1⟩ := max_lt_iff.mp hg'
  obtain ⟨δ,hd,hd',hh⟩ := choose_pos (f := fun d => 4*b^2-g^2*(1+d))
    (y := 0) (by fun_prop) (by nlinarith)
  let T := 4/(2*lam+g-4*c)
  have hT : 0 < T := div_pos (by norm_num) (by linarith)
  have h1 : 4*(c*T)+3 < 2*lam*T+g*T := by
    have he : T*(2*lam+g-4*c) = 4 := div_mul_cancel₀ _ (by linarith)
    linarith
  obtain ⟨t,ht,_,h2⟩ := choose_pos
    (f := fun x => 2*lam*(T-18*(c*T)*x)+g*(T-18*(c*T)*x))
    (y := 4*(c*T)+3) (by fun_prop) (by simpa using h1)
  let R := 9*(c*T)/t^2
  let p := 12*g*T/δ^2
  have hR : 0 < R := by unfold R; positivity
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨q,hq,_,h3⟩ := choose_pos
    (f := fun x => 2*lam*(T-18*(c*T)*t) + g*(T-18*(c*T)*t-3*R*x) - 3*p*x^4)
    (y := 4*(c*T)+3) (by fun_prop) (by simpa using h2)
  exact ⟨⟨g,δ,T,R,t,p,q,hg,hd,hd'.le,hT,hR,ht,hp,hq,by linarith,
    by unfold p; rw [mul_div_cancel₀ _ (by positivity)],
    by unfold R; rw [div_mul_cancel₀ _ (by positivity)],h3⟩⟩

theorem eventual_loss {C R q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℝ in atTop, loss (C*n) R n ≤ (q^2*n)^2 := by
  let d := 2*(12*R^2+2)^2
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop ((24*R*C+d)/q^4)),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with n hn h1 h0
  have h2 := (div_le_iff₀ (by positivity : 0 < q^4)).mp hn
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg n)
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ d by unfold d;positivity)
  have h5 : 24*R*C*Real.sqrt n+d ≤ n*q^4 := by
    nlinarith only [h3,h4,congrArg (fun x => x*q^4) (Real.sq_sqrt h0.le)]
  unfold d at h5
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left h5 h0.le]


theorem Setup.contradiction {b c n m : ℝ} (S : Setup b c)
    (hn : 0 < n) (hp : 2*S.p ≤ n)
    (hm : S.T*n*Real.sqrt n ≤ m + 18*(c*S.T)*S.t*n*Real.sqrt n)
    (h : 2*(lam*m/Real.sqrt n - n) +
      (S.g/Real.sqrt n)*(m-3*(n*(S.R*S.q*Real.sqrt n))) -
      S.p/n*(3*(S.q^2*n)^2) ≤ 4*(c*S.T*n)+n*(2*(S.p/n))) : False := by
  have hr := Real.sqrt_pos_of_pos hn
  let M := S.T-18*(c*S.T)*S.t
  have h0 : M*n*Real.sqrt n ≤ m := by unfold M;linarith
  have h1 : lam*(M*n) ≤ lam*m/Real.sqrt n := by
    rw [le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left h0 lam_pos.le]
  have h2 : S.g*(M-3*S.R*S.q)*n ≤ S.g/Real.sqrt n * (m-3*(n*(S.R*S.q*Real.sqrt n))) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left h0 S.hg.le]
  rw [show S.p/n*(3*(S.q^2*n)^2) = 3*S.p*S.q^4*n by field_simp,
      show n*(2*(S.p/n)) = 2*S.p by field_simp] at h
  have hx := mul_lt_mul_of_pos_right S.gap hn
  unfold M at h1 h2
  linarith only [h,h1,h2,hp,hx]


variable {V : Type} [Fintype V]

theorem normalize_bad (z : Mat V) (hz : Anti z) (c T : ℝ) (hT : 0 < T)
    (hn : 0 < num V) (hbad : ∀ f, Real.sqrt (num V) * pay z f < c * total z) :
    ∃ w : Mat V, Anti w ∧ Cap w (c*T*num V) ∧ total w = T*num V*Real.sqrt (num V) := by
  have hm : 0 < total z := by
    have h := hbad (fun _ => 0)
    simp [pay,cmp] at h
    exact lt_of_le_of_ne (show 0 ≤ total z by unfold total;positivity) (by intro e;rw [← e,mul_zero] at h;exact lt_irrefl _ h)
  let A := T*num V*Real.sqrt (num V)/total z
  have ha : 0 < A := by unfold A;positivity
  let w := fun i j => A*z i j
  refine ⟨w,?_,?_,?_⟩
  · intro i j;unfold w;rw [hz i j,mul_neg]
  · intro f
    have he : pay w f = A * pay z f := by simp only [pay,w,mul_assoc,mul_sum]
    rw [he]
    unfold A
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith only [mul_lt_mul_of_pos_left (hbad f) (mul_pos hT hn)]
  · have he : total w = A * total z := by simp only [total,w,abs_mul,abs_of_pos ha,mul_sum]
    rw [he];exact div_mul_cancel₀ _ hm.ne'

theorem boost {b c N : ℝ} (hb : 0 < b) (hc : 0 < c) (hw : Win b N)
    (h : c < (lam+b)/2) : ∃ N' : ℝ, Win c N' := by
  obtain ⟨S⟩ := setup_exists hb hc h
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventual_loss (C := c*S.T) (R := S.R) S.hq)
  refine ⟨max (max 1 (8*N)) (max (2*S.p) L),?_⟩
  intro U inst hn z hz
  obtain ⟨hN,hL'⟩ := max_le_iff.mp hn
  obtain ⟨h1,h2⟩ := max_le_iff.mp hN
  obtain ⟨h3,h4⟩ := max_le_iff.mp hL'
  have hn0 : 0 < num U := by linarith
  by_contra! hbad
  obtain ⟨y,hy,hy',hm⟩ := normalize_bad z hz c S.T S.hT hn0 hbad
  obtain ⟨w,hw1,hw2,hw3,hw4,hw5⟩ := trim_regular hy hy' S.ht S.hR S.cutoff
  rw [hm] at hw4 hw5
  have hcap := gain_cap hw1 hw2 hw hn0 S.hd S.hd' h2 hb S.hg S.group hw4 S.hp S.penalty
  exact S.contradiction hn0 h3 hw5 (gain_floor hw1 hw2 hw3 S.hR S.hq hn0
    (div_nonneg S.hg.le (Real.sqrt_nonneg _)) (div_nonneg S.hp.le hn0.le)
    (hL _ h4) hcap)


theorem start_win : Win (lam/4) 1 := by
  intro U inst hn z hz
  have h0 : 0 < num U := by linarith
  by_contra! hb
  obtain ⟨w,hw,hc,hm⟩ := normalize_bad z hz (lam/4) 1 one_pos h0 hb
  have he (x : Finset U) : ∑ i, |rowRead w x i| ≤ 3*(lam/4*1*num U) := by
    have h := cap_box hw hc (spin x) (fun i => (spin_abs x i).le)
    simpa only [lin,rowRead,mul_comm (spin x _)] using h
  have hh := sum_le_sum (s := univ) (fun i _ => row_bound (w i) i (hw.diag i))
  rw [← mul_sum,← mul_sum,← expect_sum_comm] at hh
  have h1 := expect_le_expect (s := univ) (fun x _ => he x)
  rw [Fintype.expect_const] at h1
  have h2 : lam * total w ≤ Real.sqrt (num U) * (3*(lam/4*1*num U)) :=
    hh.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
  rw [hm] at h2
  linarith only [h2,show 0 < lam * num U * Real.sqrt (num U) by
    exact mul_pos (mul_pos lam_pos h0) (Real.sqrt_pos_of_pos h0)]

theorem win_below {c : ℝ} (hc : c < lam) : ∃ N, Win c N := by
  let A := lam - lam/4
  have hA : 0 < A := by unfold A; linarith [lam_pos]
  let r : ℝ := 3/4
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  let b := fun m : ℕ => lam - r^m * A
  have h (m : ℕ) : 0 < b m ∧ ∃ N, Win (b m) N := by
    induction m with
    | zero =>
      rw [show b 0 = lam/4 by simp [b,A]]
      exact ⟨by linarith [lam_pos],1,start_win⟩
    | succ m ih =>
      obtain ⟨hp,N,hN⟩ := ih
      have ht : b (m+1) = lam/4 + 3/4*b m := by
        unfold b
        rw [pow_succ,show r = 3/4 by rfl];ring
      have hpos : 0 < b (m+1) := by linarith [lam_pos]
      have hm : b m < lam := sub_lt_self _ (mul_pos (pow_pos hr _) hA)
      exact ⟨hpos,boost hp hpos hN (by linarith)⟩
  have ht : Tendsto b atTop (𝓝 lam) := by
    simpa [b] using (tendsto_const_nhds (x := lam)).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const A)
  obtain ⟨m,hm⟩ := (ht.eventually_const_lt hc).exists
  obtain ⟨N,hN⟩ := (h m).2
  refine ⟨N,?_⟩
  intro U inst hn z hz
  obtain ⟨f,hf⟩ := hN hn z hz
  exact ⟨f,(mul_le_mul_of_nonneg_right hm.le (by unfold total; positivity)).trans hf⟩

#print axioms win_below

end Certificate