import V8Math.QuadRounding

open Real MeasureTheory Set
open scoped BigOperators Real
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
namespace V8.RealModel
noncomputable section
namespace QuadCheck

def shortHorner (degree k X : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let z := shortHorner degree k X n
    let den := 2*S*S*(degree-n)
    (S/(k*(degree-1-n)+1)+X*z.2/den, X*z.1/den)

private theorem shortHorner_step (degree k x n i : ℕ) (hi : n+i+1 = degree) :
    |ungrid (shortHorner degree k (x^2) (n+1)) -
      (term k i + arg x/(i+1:ℝ)*ungrid (shortHorner degree k (x^2) n))| ≤ 2/S := by
  have he : degree-1-n=i := by omega
  have hf : degree-n=i+1 := by omega
  rw [shortHorner,he,hf]
  let z := shortHorner degree k (x^2) n
  have h := round_pair S (k*i+1) (x^2*z.2) (x^2*z.1) (2*S*S*(i+1))
    (by omega) (by have := S_pos; positivity)
  have hh : term k i + arg x/(i+1:ℝ)*ungrid z =
      ((S:ℝ)/(↑(k*i+1):ℝ)+(↑(x^2*z.2):ℝ)/(↑(2*S*S*(i+1)):ℝ)-
        (↑(x^2*z.1):ℝ)/(↑(2*S*S*(i+1)):ℝ))/S := by
    unfold term arg ungrid
    push_cast
    field_simp [grid_pos.ne']
    ring
  rw [hh]
  exact h

private def shortStage (degree k x i : ℕ) :=
  series k (arg x) i+mon (arg x) i*ungrid (shortHorner degree k (x^2) (degree-i))

private theorem shortStage_step (degree k x : ℕ) {i : ℕ} (hi : i < degree) :
    |shortStage degree k x i-shortStage degree k x (i+1)| ≤ mon |arg x| i*(2/S) := by
  let n := degree-1-i
  have hm : |mon (arg x) i| = mon |arg x| i := by
    rw [mon,mon,abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ))]
  have he : shortStage degree k x i-shortStage degree k x (i+1) = mon (arg x) i*
      (ungrid (shortHorner degree k (x^2) (n+1))-
      (term k i+arg x/(i+1:ℝ)*ungrid (shortHorner degree k (x^2) n))) := by
    rw [shortStage,shortStage,show degree-i=n+1 by omega,show degree-(i+1)=n by omega,
      mon_succ,series_def,series_def,Finset.sum_range_succ]
    ring
  rw [he,abs_mul,← hm]
  exact mul_le_mul_of_nonneg_left (shortHorner_step degree k x n i (by omega)) (abs_nonneg _)

theorem shortHorner_error (degree k : ℕ) {x : ℕ} (hx : x ≤ 12*S) :
    |ungrid (shortHorner degree k (x^2) degree)-series k (arg x) degree| < 1/10^64 := by
  have hAbs : |shortStage degree k x 0-shortStage degree k x degree| ≤ exp |arg x| * (2/S) := by
    calc
      _ ≤ ∑ i ∈ Finset.range degree, |shortStage degree k x i-shortStage degree k x (i+1)| := by
        rw [← Finset.sum_range_sub' (shortStage degree k x) degree]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun i hi => shortStage_step degree k x (Finset.mem_range.mp hi))
        |>.trans (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (abs_nonneg _) degree) (by positivity))
  have hStart : shortStage degree k x 0 = ungrid (shortHorner degree k (x^2) degree) := by
    simp [shortStage,series_def,mon]
  have hStop : shortStage degree k x degree = series k (arg x) degree := by
    simp [shortStage,shortHorner,ungrid]
  rw [hStart,hStop] at hAbs
  exact hAbs.trans_lt (stage_cost hx)


end QuadCheck
end
end V8.RealModel