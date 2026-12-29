module

public import Frontier.PerimeterScale
public import Frontier.MassRepair
public import Frontier.MinProperties

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

/-- Recover any loss up to half the prescribed volume. No bound on the
perimeter of the original competitor is assumed. -/
theorem exists_volume_repair (hn : 1 ≤ n) (hv : 0 < v)
    (hE : Model.body E) (hs : E ⊆ Metric.closedBall 0 R)
    (hV : volume E = ENNReal.ofReal w) (hw : v / 2 ≤ w) (hle : w ≤ v) :
    ∃ F, Model.body F ∧ E ⊆ F ∧ F ⊆ Metric.closedBall 0 (3 * R) ∧
      volume F = ENNReal.ofReal v ∧
      Model.perimeter F ≤ ENNReal.ofReal (v / w) * Model.perimeter E := by
  obtain ⟨x,hx⟩ := hE.2.2.mono interior_subset
  obtain ⟨r,hr,hr',he,hl⟩ := repair_factor hn hv hw hle
  refine ⟨restoreSet E x r, restoreSet_body hE hx hr, restoreSet_contains hE.2.1 hx hr,
    restoreSet_bound hs hx hr hr',restoreSet_volume hE hx hr hV he,?_⟩
  rw [restoreSet, perimeter_translation, perimeter_smul hn E (zero_lt_one.trans_le hr)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hl) bot_le

/-- Bulk cost on a nested pair, with no differentiability assumption. -/
theorem bulk_nested_bound {B : ℝ} (hc : Continuous g) (hk : IsCompact K)
    (he : MeasurableSet E) (hs : E ⊆ K) (hg : ∀ x ∈ K, ‖g x‖ ≤ B) :
    |(∫ x in K, g x) - ∫ x in E, g x| ≤ B * (volume.real K - volume.real E) := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g)
    ((measure_mono (show K \ E ⊆ K from sdiff_subset)).trans_lt hk.measure_lt_top)
    (fun x hx => hg x hx.1)
  rwa [setIntegral_sdiff he (hc.continuousOn.integrableOn_compact hk) hs,
    Real.norm_eq_abs, measureReal_sdiff hs he hk.measure_lt_top.ne] at h

/-- Compare the two bulk terms through their common subset. -/
theorem repair_bulk_bound {B : ℝ} (hc : Continuous g) (hk : IsCompact K)
    (hf : IsCompact F) (he : MeasurableSet E) (hs : E ⊆ K) (hs' : E ⊆ F)
    (hg : ∀ x ∈ K, ‖g x‖ ≤ B) (hg' : ∀ x ∈ F, ‖g x‖ ≤ B)
    (hv : 0 < v) (hw : 0 < w) (hK : volume K = ENNReal.ofReal v)
    (hF : volume F = ENNReal.ofReal v) (hE : volume E = ENNReal.ofReal w) :
    (∫ x in F, g x) - ∫ x in K, g x ≤ 2 * B * (v - w) := by
  have hl := (abs_le.mp (bulk_nested_bound hc hk he hs hg)).1
  have hu := (abs_le.mp (bulk_nested_bound hc hf he hs' hg')).2
  simp only [Measure.real, hK, hF, hE, ENNReal.toReal_ofReal hv.le,
    ENNReal.toReal_ofReal hw.le] at hl hu
  linarith only [hl, hu]

/-- At a convex-class minimum, the perimeter comparison with a smaller
body carries a volume-ratio factor. -/
theorem repair_perimeter_bound (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hK : Model.convexMin g v K) (hR : 0 ≤ R) (hs : K ⊆ Metric.closedBall 0 R)
    {B : ℝ} (hB : ∀ x ∈ Metric.closedBall 0 (3 * R), ‖g x‖ ≤ B)
    (hE : Model.body E) (hEK : E ⊆ K) (hp : Model.perimeter E < ⊤)
    (hV : volume E = ENNReal.ofReal w) (hw : v / 2 ≤ w) (hle : w ≤ v) :
    (Model.perimeter K).toReal ≤ v / w * (Model.perimeter E).toReal + 2 * B * (v - w) := by
  obtain ⟨F,hF,hEF,hFR,hFV,hFP⟩ := exists_volume_repair hn hv hE (hEK.trans hs) hV hw hle
  have hw' := (half_pos hv).trans_le hw
  have htop : ENNReal.ofReal (v / w) * Model.perimeter E < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp
  have hpf : Model.finitePerimeter F := ⟨hF.1.measurableSet, hFP.trans_lt htop⟩
  have hp' := ENNReal.toReal_mono htop.ne hFP
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hv hw').le] at hp'
  have hm := hK.2.2 F hF hFV
  rw [(convex_min_properties hn hv hg hK).2.2.2,
    energy_eq_real_bounded hpf hF.1.isBounded hg, EReal.coe_le_coe_iff] at hm
  have hc : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  have hkr : K ⊆ Metric.closedBall 0 (3 * R) :=
    hs.trans (Metric.closedBall_subset_closedBall (by linarith only [hR]))
  have ht := repair_bulk_bound hc hK.1.1 hF.1 hE.1.measurableSet hEK hEF
    (fun x hx => hB x (hkr hx)) (fun x hx => hB x (hFR hx)) hv hw' hK.2.1 hFV hV
  linarith only [hm,hp',ht]

end Crossing.Contact
end
