import V8Math.OrderInverse
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.Ranks
noncomputable section

private def oppositeMap (u : ℝ) : ℝ × ℝ := (u,1-u)

private theorem oppositeMap_meas : Measurable oppositeMap := by
  unfold oppositeMap
  fun_prop

def oppositeUniform : Measure (ℝ × ℝ) := uniformCoin.map oppositeMap

instance oppositeUniform_prob : IsProbabilityMeasure oppositeUniform :=
  (Measure.isProbabilityMeasure_map_iff oppositeMap_meas.aemeasurable).mpr inferInstance

theorem opposite_fst : MeasurePreserving Prod.fst oppositeUniform uniformCoin := by
  refine ⟨measurable_fst,?_⟩
  rw [oppositeUniform,Measure.map_map measurable_fst oppositeMap_meas]
  exact Measure.map_id

theorem opposite_snd : MeasurePreserving Prod.snd oppositeUniform uniformCoin := by
  refine ⟨measurable_snd,?_⟩
  rw [oppositeUniform,Measure.map_map measurable_snd oppositeMap_meas]
  exact complement_law.map_eq

private theorem opposite_intersection {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hX : MeasurePreserving Prod.fst P uniformCoin)
    (hY : MeasurePreserving Prod.snd P uniformCoin)
    {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g) (a b : ℝ) :
    oppositeUniform {p | a < f p.1 ∧ b < g p.2} ≤ P {p | a < f p.1 ∧ b < g p.2} := by
  let A : Set (ℝ × ℝ) := {p | a < f p.1}
  let B : Set (ℝ × ℝ) := {p | b < g p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hf.measurable.comp measurable_fst)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hg.measurable.comp measurable_snd)
  have hAeq : oppositeUniform A = P A := by
    have hm : MeasurableSet {u | a < f u} := measurableSet_lt measurable_const hf.measurable
    calc
      _ = uniformCoin {u | a < f u} := by
        rw [← opposite_fst.map_eq,Measure.map_apply measurable_fst hm]
        rfl
      _ = _ := by
        rw [← hX.map_eq,Measure.map_apply measurable_fst hm]
        rfl
  have hBeq : oppositeUniform B = P B := by
    have hm : MeasurableSet {u | b < g u} := measurableSet_lt measurable_const hg.measurable
    calc
      _ = uniformCoin {u | b < g u} := by
        rw [← opposite_snd.map_eq,Measure.map_apply measurable_snd hm]
        rfl
      _ = _ := by
        rw [← hY.map_eq,Measure.map_apply measurable_snd hm]
        rfl
  change oppositeUniform (A ∩ B) ≤ P (A ∩ B)
  by_cases h : (oppositeMap ⁻¹' (A ∩ B)).Nonempty
  · obtain ⟨u,hu⟩ := h
    have hu₁ : a < f u := hu.1
    have hu₂ : b < g (1-u) := hu.2
    have huniv : oppositeMap ⁻¹' (A ∪ B) = univ := by
      apply eq_univ_of_forall
      intro v
      rcases le_total v u with hv|hv
      · exact Or.inl (hu₁.trans_le (hf hv))
      · exact Or.inr (hu₂.trans_le (hg (sub_le_sub_left hv 1)))
    have hUE : oppositeUniform (A ∪ B) = 1 := by
      rw [oppositeUniform,Measure.map_apply oppositeMap_meas (hA.union hB),huniv,measure_univ]
    have hl := measure_union_add_inter (μ := oppositeUniform) A hB
    have hr := measure_union_add_inter (μ := P) A hB
    rw [hUE,hAeq,hBeq,← hr] at hl
    have hP : P (A ∪ B) ≤ 1 := by
      simpa only [measure_univ] using (measure_mono (μ := P) (subset_univ (A ∪ B)))
    have hI : 1 + oppositeUniform (A ∩ B) ≤ 1 + P (A ∩ B) :=
      hl.le.trans (add_le_add_left hP _)
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hI
  · rw [oppositeUniform,Measure.map_apply oppositeMap_meas (hA.inter hB),
      not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact zero_le

private theorem product_layer {X : Type*} [MeasurableSpace X] (P : Measure X) [SFinite P]
    {f g : X → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x*g x) ∂P) =
      ∫⁻ b in Ioi (0:ℝ), ∫⁻ a in Ioi (0:ℝ), P {x | a < f x ∧ b < g x} := by
  let J := volume.restrict (Ioi (0:ℝ))
  let layer : X × ℝ → ℝ≥0∞ :=
    {z : X × ℝ | z.2 < g z.1}.indicator (fun z => ENNReal.ofReal (f z.1))
  have ml : Measurable layer :=
    (mf.comp measurable_fst).ennreal_ofReal.indicator
      (measurableSet_lt measurable_snd (mg.comp measurable_fst))
  have hInner (x : X) :
      (∫⁻ b, layer (x,b) ∂J) = ENNReal.ofReal (f x*g x) := by
    change (∫⁻ b, (Iio (g x)).indicator (fun _ => ENNReal.ofReal (f x)) b ∂J) = _
    rw [lintegral_indicator measurableSet_Iio,lintegral_const,Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_Iio]
    rw [show Iio (g x) ∩ Ioi 0 = Ioo 0 (g x) by ext y; simp [and_comm],
      Real.volume_Ioo,sub_zero,ENNReal.ofReal_mul (hf x)]
  have hOuter (b : ℝ) :
      (∫⁻ x, layer (x,b) ∂P) = ∫⁻ a, P {x | a < f x ∧ b < g x} ∂J := by
    let B : Set X := {x | b < g x}
    have mB : MeasurableSet B := measurableSet_lt measurable_const mg
    change (∫⁻ x, B.indicator (fun x => ENNReal.ofReal (f x)) x ∂P) = _
    rw [lintegral_indicator mB,lintegral_eq_lintegral_meas_lt (P.restrict B) (ae_of_all _ hf)
      mf.aemeasurable]
    apply lintegral_congr
    intro a
    rw [Measure.restrict_apply (measurableSet_lt measurable_const mf)]
    rfl
  change _ = ∫⁻ b, (∫⁻ a, P {x | a < f x ∧ b < g x} ∂J) ∂J
  simp_rw [← hInner,← hOuter]
  rw [← lintegral_prod layer ml.aemeasurable,lintegral_prod_symm layer ml.aemeasurable]

theorem opposite_pair_product {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hX : MeasurePreserving Prod.fst P uniformCoin)
    (hY : MeasurePreserving Prod.snd P uniformCoin)
    {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hf0 : ∀ x, 0 ≤ f x) :
    (∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂oppositeUniform) ≤
      ∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂P := by
  have mx : Measurable (fun z : ℝ × ℝ => f z.1) := hf.measurable.comp measurable_fst
  have my : Measurable (fun z : ℝ × ℝ => g z.2) := hg.measurable.comp measurable_snd
  rw [product_layer oppositeUniform mx my (fun z => hf0 z.1),
      product_layer P mx my (fun z => hf0 z.1)]
  exact lintegral_mono fun b => lintegral_mono fun a => opposite_intersection hX hY hf hg a b


def quantileCoupling (f g : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  uniformCoin.map (fun u => (f u,g (1-u)))

theorem quantileCoupling_probability {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    IsProbabilityMeasure (quantileCoupling f g) :=
  (Measure.isProbabilityMeasure_map_iff (hf.prodMk (hg.comp
    (measurable_const.sub measurable_id))).aemeasurable).mpr inferInstance

theorem quantileCoupling_first {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurePreserving Prod.fst (quantileCoupling f g) (uniformCoin.map f) := by
  refine ⟨measurable_fst,?_⟩
  have mq : Measurable (fun u : ℝ => (f u,g (1-u))) :=
    hf.prodMk (hg.comp (measurable_const.sub measurable_id))
  simp only [quantileCoupling,Measure.map_map measurable_fst mq,Function.comp_def]

theorem quantileCoupling_second {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurePreserving Prod.snd (quantileCoupling f g) (uniformCoin.map g) := by
  refine ⟨measurable_snd,?_⟩
  have hR : Measurable (fun u : ℝ => 1-u) := measurable_const.sub measurable_id
  have mq : Measurable (fun u : ℝ => (f u,g (1-u))) := hf.prodMk (hg.comp hR)
  rw [quantileCoupling,Measure.map_map measurable_snd mq]
  change Measure.map (g ∘ fun u : ℝ => 1-u) uniformCoin = _
  rw [← Measure.map_map hg hR]
  change (uniformCoin.map complement).map g = _
  rw [complement_law.map_eq]

private theorem quantileCoupling_intersection {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {a b : ℝ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (hX : MeasurePreserving Prod.fst P (uniformCoin.map a))
    (hY : MeasurePreserving Prod.snd P (uniformCoin.map b))
    {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g) (s t : ℝ) :
    quantileCoupling a b {p | s < f p.1 ∧ t < g p.2} ≤ P {p | s < f p.1 ∧ t < g p.2} := by
  let Q := quantileCoupling a b
  have : IsProbabilityMeasure Q := quantileCoupling_probability ha.measurable hb.measurable
  let A : Set (ℝ × ℝ) := {p | s < f p.1}
  let B : Set (ℝ × ℝ) := {p | t < g p.2}
  let q : ℝ → ℝ × ℝ := fun u => (a u,b (1-u))
  have mq : Measurable q := ha.measurable.prodMk (hb.measurable.comp (measurable_const.sub measurable_id))
  have hQA : MeasurePreserving Prod.fst Q (uniformCoin.map a) :=
    quantileCoupling_first ha.measurable hb.measurable
  have hQB : MeasurePreserving Prod.snd Q (uniformCoin.map b) :=
    quantileCoupling_second ha.measurable hb.measurable
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hf.measurable.comp measurable_fst)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hg.measurable.comp measurable_snd)
  have hAeq : Q A = P A := by
    have mA : MeasurableSet {u | s < f u} := measurableSet_lt measurable_const hf.measurable
    rw [show A = Prod.fst ⁻¹' {u | s < f u} from rfl,
      ← Measure.map_apply measurable_fst mA,← Measure.map_apply measurable_fst mA,hQA.map_eq,hX.map_eq]
  have hBeq : Q B = P B := by
    have mB : MeasurableSet {u | t < g u} := measurableSet_lt measurable_const hg.measurable
    rw [show B = Prod.snd ⁻¹' {u | t < g u} from rfl,
      ← Measure.map_apply measurable_snd mB,← Measure.map_apply measurable_snd mB,hQB.map_eq,hY.map_eq]
  change Q (A ∩ B) ≤ P (A ∩ B)
  by_cases h : (q ⁻¹' (A ∩ B)).Nonempty
  · obtain ⟨u,hu⟩ := h
    have hu₁ : s < f (a u) := hu.1
    have hu₂ : t < g (b (1-u)) := hu.2
    have huniv : q ⁻¹' (A ∪ B) = univ := by
      apply eq_univ_of_forall
      intro v
      rcases le_total v u with hv|hv
      · exact Or.inl (hu₁.trans_le (hf (ha hv)))
      · exact Or.inr (hu₂.trans_le (hg (hb (sub_le_sub_left hv 1))))
    have hUE : Q (A ∪ B) = 1 := by
      change (uniformCoin.map q) (A ∪ B) = 1
      rw [Measure.map_apply mq (hA.union hB),huniv,measure_univ]
    have hl := measure_union_add_inter (μ := Q) A hB
    have hr := measure_union_add_inter (μ := P) A hB
    rw [hUE,hAeq,hBeq,← hr] at hl
    have hP : P (A ∪ B) ≤ 1 := by
      simpa only [measure_univ] using (measure_mono (μ := P) (subset_univ (A ∪ B)))
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
      (hl.le.trans (add_le_add_left hP _))
  · change (uniformCoin.map q) (A ∩ B) ≤ _
    rw [Measure.map_apply mq (hA.inter hB),not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact zero_le

theorem quantileCoupling_pair_product {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {a b : ℝ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (hX : MeasurePreserving Prod.fst P (uniformCoin.map a))
    (hY : MeasurePreserving Prod.snd P (uniformCoin.map b))
    {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g) (hf0 : ∀ x, 0 ≤ f x) :
    (∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂quantileCoupling a b) ≤
      ∫⁻ xy, ENNReal.ofReal (f xy.1*g xy.2) ∂P := by
  have := quantileCoupling_probability ha.measurable hb.measurable
  have mx : Measurable (fun z : ℝ × ℝ => f z.1) := hf.measurable.comp measurable_fst
  have my : Measurable (fun z : ℝ × ℝ => g z.2) := hg.measurable.comp measurable_snd
  rw [product_layer (quantileCoupling a b) mx my (fun z => hf0 z.1),
      product_layer P mx my (fun z => hf0 z.1)]
  exact lintegral_mono fun t => lintegral_mono fun s => quantileCoupling_intersection ha hb hX hY hf hg s t
end
end V8.RealModel.Ranks
