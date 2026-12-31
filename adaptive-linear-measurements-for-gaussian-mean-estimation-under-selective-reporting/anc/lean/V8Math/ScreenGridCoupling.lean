import V8Math.OppositeRisk
import V8Math.OrderCoupling
import V8Math.ScreenGridQuantile

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace V8.RealModel.Ranks
noncomputable section

def negClip (B x : ℝ) := max 0 (min B (-x))

theorem negClip_antitone (B : ℝ) : Antitone (negClip B) := by
  intro x y h
  exact max_le_max le_rfl (min_le_min_left B (neg_le_neg h))

theorem negClip_bounds {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : negClip B x ∈ Icc 0 B :=
  ⟨le_max_left _ _,max_le hB (min_le_left _ _)⟩

theorem negClip_eq {B x : ℝ} (hx : x ∈ Icc (-B) 0) : negClip B x = -x :=
by rw [negClip,min_eq_right (neg_le.mp hx.1),max_eq_right (neg_nonneg.mpr hx.2)]

private theorem average_negClip_map {n k : ℕ} {B : ℝ} {a : ℝ → ℝ}
    (ha : Monotone a) (hRange : ∀ x, a x ∈ Icc (-B) 0) (u : Reports n) :
    average k (negClip B) (fun i => a (u i)) = average k (fun x => -a x) u := by
  change average k (negClip B) (a ∘ u) = _
  simp only [average,total,order_monotone_map (s:=univ) (ha.monotoneOn univ) (fun _ => mem_univ _)]
  simp only [negClip_eq (hRange _)]

theorem quantileCoupling_rank_loss {n k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {a b : ℝ → ℝ}
    (ha : Monotone a) (hb : Monotone b)
    (haR : ∀ x, a x ∈ Icc (-B) 0) (hbR : ∀ x, b x ∈ Icc (-B) 0)
    (hX : MeasurePreserving Prod.fst P (uniformCoin.map a))
    (hY : MeasurePreserving Prod.snd P (uniformCoin.map b)) :
    (∫ z, (average k (negClip B) (firstOf z)-average k (negClip B) (secondOf z))^2
      ∂Measure.pi (fun _ : Fin n => P)) ≤
      ∫ u : Reports n, (average k (fun x => -a x) u-average k (fun x => -b x) (mirror u))^2
        ∂uniformSample n := by
  let Q := quantileCoupling a b
  have : IsProbabilityMeasure Q := quantileCoupling_probability ha.measurable hb.measurable
  let F : Reports n → ℝ := average k (negClip B)
  have hm : Measurable F := average_meas n k (negClip_antitone B).measurable
  have haF : Antitone F := average_coordinate_anti k (negClip_antitone B)
  have hf : ∀ u, F u ∈ Icc 0 ((n:ℝ)*B/k) :=
    fun u => average_mem_Icc (n:=n) k (negClip_bounds hB) u
  have : IsProbabilityMeasure (uniformCoin.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (uniformCoin.map b) :=
    (Measure.isProbabilityMeasure_map_iff hb.measurable.aemeasurable).mpr inferInstance
  have hr := independent_squared_loss_compare (fun _ : Fin n => P) (fun _ => Q)
    (fun _ => uniformCoin.map a) (fun _ => uniformCoin.map b)
    (fun _ => quantileCoupling_first ha.measurable hb.measurable)
    (fun _ => quantileCoupling_second ha.measurable hb.measurable) (fun _ => hX) (fun _ => hY)
    (fun _ _ _ hu hv h0 => quantileCoupling_pair_product ha hb hX hY hu hv h0)
    hm hm haF haF hf hf
  refine hr.trans_eq ?_
  let e : ℝ → ℝ × ℝ := fun u => (a u,b (1-u))
  have he : Measurable e := ha.measurable.prodMk (hb.measurable.comp (measurable_const.sub measurable_id))
  have hMap : MeasurePreserving (fun u : Reports n => fun i => e (u i))
      (uniformSample n) (Measure.pi (fun _ : Fin n => Q)) :=
    measurePreserving_pi (fun _ => uniformCoin) (fun _ => Q) (f := fun _ => e) (fun _ => ⟨he,rfl⟩)
  rw [← hMap.map_eq,integral_map hMap.measurable.aemeasurable]
  · apply integral_congr_ae (ae_of_all _ ?_)
    intro u
    change (average k (negClip B) (fun i => a (u i))-
      average k (negClip B) (fun i => b (mirror u i)))^2 = _
    rw [average_negClip_map ha haR,average_negClip_map hb hbR]
  · apply Measurable.aestronglyMeasurable
    exact ((hm.comp (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i))).sub
      (hm.comp (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)))).pow_const 2

end
end V8.RealModel.Ranks