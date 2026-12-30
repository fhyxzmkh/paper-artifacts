import IntegerCube
set_option autoImplicit false
noncomputable section
namespace Preprint.Lattice
variable {T : ℕ} {q : ℝ}
def weight (q : ℝ) (z : Point T) := q^(rad z) * (1-q)⁻¹
def law (q : ℝ) (z : Point T) := weight q z / A T q

theorem mix (hq : 0 < q) (hl : q < 1)
    (f : Point T → ℝ) (hf : ∀ z, 0 ≤ f z)
    (v : ℕ → ℝ) (hv : ∀ r, HasSum (fun z => iid (box r) z * f z) (v r))
    {a : ℝ} (ha : HasSum (fun r => v r * q^r) a) :
    HasSum (fun z => weight q z * f z) a := by
  let w := fun p : ℕ × Point T => iid (box p.1) p.2 * f p.2 * q^p.1
  have hw (r : ℕ) : HasSum (fun z => w (r,z)) (v r * q^r) :=
    (hv r).mul_right _
  have he (r : ℕ) : ∑' z, w (r,z) = v r * q^r := (hw r).tsum_eq
  have hs : Summable w := by
    apply (summable_prod_of_nonneg (f:=w) ?_).mpr
    · refine ⟨fun r => (hw r).summable, ?_⟩
      simp_rw [he]
      exact ha.summable
    · intro p
      unfold w
      rw [cube]
      exact mul_nonneg (mul_nonneg (by split <;> norm_num) (hf _)) (by positivity)
  have hd : HasSum w a := by
    have e : ∑' p, w p = a := by
      rw [hs.tsum_prod]
      simp_rw [he]
      exact ha.tsum_eq
    exact e ▸ hs.hasSum
  apply ((Equiv.prodComm (Point T) ℕ).hasSum_iff.mpr hd).prod_fiberwise
  intro z
  simp only [Function.comp_apply, Equiv.prodComm_apply,w,cube]
  rw [← hasSum_nat_add_iff' (rad z)]
  rw [Finset.sum_eq_zero (by
    intro i hi
    simp [(Finset.mem_range.mp hi).not_ge]), sub_zero]
  convert ((hasSum_geometric_of_lt_one hq.le hl).mul_left (q^rad z)).mul_right (f z) using 1
  funext r
  simp [pow_add]
  ring
  rfl

theorem partition (hq : 0 < q) (hl : q < 1) :
    HasSum (weight (T:=T) q) (A T q) := by
  simpa using mix hq hl (fun _ : Point T => 1) (fun _ => by norm_num)
    (fun r => width r ^ T) (fun r => by simpa using mass (boxMass r) T) (series T hq hl)

theorem normalized (hq : 0 < q) (hl : q < 1) :
    HasSum (law (T:=T) q) 1 := by
  have e := (partition (T:=T) hq hl).div_const (A T q)
  rw [div_self (Apos T hq hl).ne'] at e
  exact e

theorem positive (hq : 0 < q) (hl : q < 1) (z : Point T) : 0 < law q z := by
  have := Apos T hq hl
  have : 0 < 1-q := by linarith
  unfold law weight
  positivity

theorem second (hq : 0 < q) (hl : q < 1) (t : Fin T) :
    HasSum (fun z : Point T => law q z * (z t : ℝ)^2) ((A (T+2) q/A T q - 1)/12) := by
  have hm := mix hq hl (fun z : Point T => (z t : ℝ)^2) (fun _ => sq_nonneg _)
    (fun r => width r ^ T * ((r:ℝ)*(r+1)/3))
    (fun r => oneMoment (boxMass r) (f:=fun k : ℤ => (k:ℝ)^2) (boxSecond r) T t)
    (a := (A (T+2) q - A T q)/12) (by
      convert ((series (T+2) hq hl).sub (series T hq hl)).div_const 12 using 1
      funext r
      rw [pow_add]
      unfold width
      ring)
  convert hm.div_const (A T q) using 1
  · funext z
    unfold law
    ring
  · have := (Apos T hq hl).ne'
    field_simp


theorem centered (hq : 0 < q) (hl : q < 1) (t : Fin T) :
    HasSum (fun z : Point T => law q z * (z t : ℝ)) 0 := by
  let f := fun z : Point T => law q z * (z t : ℝ)
  have hs : Summable f := by
    apply Summable.of_norm_bounded ((normalized hq hl).add (second hq hl t)).summable
    intro z
    have hp := positive hq hl z
    simp only [f, Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    rw [← mul_one_add]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg ((z t:ℝ)-1), sq_nonneg ((z t:ℝ)+1)])) hp.le
  have hneg : f ∘ (Equiv.neg (Point T)) = -f := by
    funext z
    simp [f,law,weight,rad]
  have e := (Equiv.neg (Point T)).hasSum_iff.mpr hs.hasSum
  rw [hneg] at e
  have hh := e.unique hs.hasSum.neg
  exact (show ∑' z, f z = 0 by linarith) ▸ hs.hasSum
end Preprint.Lattice
