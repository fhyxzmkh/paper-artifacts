import V8Math.PathLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

def pathShift (p : ℝ → ℝ) (d : ℝ) (t x : ℝ) := p (x+t*d)

structure SpatialField (p s ρ v : ℝ → ℝ) : Prop where
  density : ∀ d, PathField 0 (pathShift p d) (fun x => d*ρ x*p x) volume
  flux : ∀ d, PathField 0 (pathShift (fun x => v x*p x) d) (fun x => -(d*s x)*p x) volume

variable {I J : Type} [Fintype I] {B : J → I → ℝ} {C : I → I → ℝ}

def missedColumn (C : I → I → ℝ) (j : I) := unitRow j - readColumn C j

theorem missed_null (h : Represents B C) (j : I) :
    observeRows B (missedColumn C j) = 0 := by
  funext a
  rw [observeRows,missedColumn,rowRead_snd_sub,rowRead_symm _ (unitRow j),rowRead_unit]
  exact sub_eq_zero.mpr (h a j).symm

theorem null_shift {d : I → ℝ} (hd : observeRows B d = 0) (x : I → ℝ) (t : ℝ) :
    observeRows B (x+t • d) = observeRows B x := by
  funext a
  have he : rowRead (B a) d = 0 := congrFun hd a
  rw [observeRows,observeRows,rowRead_snd_add,rowRead_snd_scale,he,mul_zero,add_zero]

omit [Fintype I] in
theorem missed_piece (C : I → I → ℝ) (j i : I) :
    missedColumn C j i = (if i = j then 1 else 0)-C i j := by
  simp only [missedColumn,Pi.sub_apply,unitRow,readColumn,eq_comm]

def colProfile (j : I) (p v : ℝ → ℝ) (i : I) (x : ℝ) :=
  if i = j then v x*p x else p x

def colFlow (j : I) (d : I → ℝ) (p v : ℝ → ℝ) (i : I) := pathShift (colProfile j p v i) (d i)

def colRate (j : I) (d : I → ℝ) (p s ρ : ℝ → ℝ) (i : I) (x : ℝ) :=
  if i = j then -(d i*s x)*p x else d i*ρ x*p x

omit [Fintype I] in
theorem col_field {p s ρ v : ℝ → ℝ} (h : SpatialField p s ρ v) (j : I) (d : I → ℝ) (i : I) :
    PathField 0 (colFlow j d p v i) (colRate j d p s ρ i) volume := by
  unfold colFlow colProfile colRate
  by_cases hi : i = j
  · simp only [ite_eq_left hi];exact h.flux _
  simp only [ite_eq_right hi];exact h.density _

theorem col_product (j : I) (d : I → ℝ) (p v : ℝ → ℝ) (t : ℝ) (x : I → ℝ) :
    pathProduct (colFlow j d p v) t x =
      v ((x+t • d) j)*iidPDF I p (x+t • d) := by
  have he (i : I) : colFlow j d p v i t (x i) =
      proxyLeaf j v i ((x+t • d) i)*p ((x+t • d) i) := by
    simp only [colFlow,pathShift,colProfile,proxyLeaf,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  simp_rw [pathProduct,he,Finset.prod_mul_distrib,proxy_prod,iidPDF]

end
end V8.RealModel
