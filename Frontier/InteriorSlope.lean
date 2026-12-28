import Frontier.StaticGeometry
import Frontier.EnvelopeComparison
import Frontier.UniformSlope
import Frontier.MetricGeometry

/-! The zero-regularization source geometry of Paper I §4.
The slope is only used inside the body. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Geometry.StressMetric
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}

theorem interior_body_volume_eq (hk : Model.body K) :
    volume.restrict (interior K) = volume.restrict K := by
  apply restrict_congr_set
  have hf : ∀ᵐ x ∂volume, x ∉ frontier K := ae_iff.mpr (by simpa using hk.2.1.addHaar_frontier volume)
  filter_upwards [hf] with x hx
  exact propext ⟨fun h => interior_subset h,fun h => by
    by_contra hn
    exact hx ⟨subset_closure h,hn⟩⟩

/-- At scale zero the interior is the correct slope domain. -/
theorem interior_height_data (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K) :
    let s := height (envelope K) 0
    let p := slope (envelope K) u 0
    (∀ x ∈ interior K, 0 < s x) ∧
    (∀ x ∈ interior K, s x ^ 2 = -2 * envelope K x - ‖x‖^2 + (0:ℝ)^2) ∧
    (∀ x ∈ interior K, s x • p x = x + u x) ∧
    ContinuousOn p (interior K) ∧
    (∀ x ∈ interior K, HasGradientAt (fun z => -s z) (p x) x) := by
  intro s p
  let : NeZero n := ⟨by omega⟩
  have hs (x) (hx : x ∈ interior K) : 0 < s x := by
    have h : envelope K x < -(‖x‖^2)/2 := envelope_strict hk.1 hk.2.1 hx
    exact Real.sqrt_pos.mpr (by linarith)
  have hsq (x) (hx : x ∈ interior K) : s x ^ 2 = -2 * envelope K x - ‖x‖^2 + (0:ℝ)^2 :=
    Real.sq_sqrt (by nlinarith [envelope_le hk.1 x (interior_subset hx)])
  have hp (x) (hx : x ∈ interior K) : s x • p x = x + u x :=
    smul_inv_smul₀ (hs x hx).ne' _
  have hc : ContinuousOn (envelope K) (interior K) :=
    (envelope_convex hk.1 hk.2.1).continuousOn_interior
  have hcs : ContinuousOn s (interior K) :=
    (((continuousOn_const.mul hc).sub (continuousOn_id.norm.pow 2)).add continuousOn_const).sqrt
  have hcp : ContinuousOn p (interior K) :=
    (hcs.inv₀ (fun z hz => (hs z hz).ne')).smul
      (continuousOn_id.add (hl.continuousOn.mono interior_subset))
  have hu' : Supports (envelope K) u (interior K) :=
    fun x hx y hy => hu x (interior_subset hx) y (interior_subset hy)
  refine ⟨hs,hsq,hp,hcp,?_⟩
  simpa only [interior_interior] using gradient_neg_height hu' hsq hs hp hcp

theorem interior_slope_support (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K) :
    let s := height (envelope K) 0
    let p := slope (envelope K) u 0
    ∃ c : ℝ, 0 < c ∧
      Supports (fun z => -s z - c / 2 * ‖z‖^2) (fun z => p z - c • z) (interior K) := by
  intro s p
  obtain ⟨R,hR⟩ := hk.1.isBounded.exists_norm_le
  obtain ⟨hs,hsq,hp,_,_⟩ := interior_height_data hn hk hu hl
  let c := (Real.sqrt (1 + R^2))⁻¹
  have hu' : Supports (envelope K) u (interior K) :=
    fun x hx y hy => hu x (interior_subset hx) y (interior_subset hy)
  refine ⟨c,by unfold c; positivity,roof_support hu' hsq hs ?_ hp⟩
  intro z hz
  unfold c
  rw [inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt (1 + R^2)),mul_one]
  have hf : -(R^2) / 2 ≤ envelope K z := by
    refine envelope_greatest hk.1 (convexOn_const (-(R^2) / 2) hk.2.1) ?_ (interior_subset hz)
    intro y hy
    nlinarith [norm_nonneg y,hR y hy]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z‖])

/-- The original slope pushes volume to an absolutely continuous measure,
even though only its inverse on the image has a global Lipschitz estimate. -/
theorem interior_slope_geometry (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K) :
    let s := height (envelope K) 0
    let p := slope (envelope K) u 0
    let b := fun x => (s x * W (p x))⁻¹
    InjOn p (interior K) ∧ AEMeasurable p (volume.restrict K) ∧
    (volume.restrict K).map p ≪ volume ∧
    AEMeasurable b (volume.restrict K) ∧
    ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ p x ∧
      (∀ v, v ≠ 0 → 0 < inner ℝ (fderiv ℝ p x v) v) ∧
      (fderiv ℝ p x).toLinearMap.IsSymmetric ∧ 0 < b x ∧
      Lower (fderiv ℝ p x).toLinearMap (fderiv ℝ (normal ∘ p) x).toLinearMap (b x) := by
  intro s p b
  obtain ⟨hs,_,hsp,hcp,hg⟩ := interior_height_data hn hk hu hl
  obtain ⟨c,hc,hr⟩ := interior_slope_support hn hk hu hl
  have ha : AntilipschitzWith (Real.toNNReal c⁻¹) (fun x : interior K => p x) := by
    simpa only [sub_add_cancel] using slope_antilipschitz hr hc
  rw [← interior_body_volume_eq hk]
  have hm : AEMeasurable p (volume.restrict (interior K)) :=
    hcp.aemeasurable isOpen_interior.measurableSet
  refine ⟨?_,hm,LiMath.Measure.Source.source_ac_of_antilipschitz isOpen_interior.measurableSet hm ha,?_,?_⟩
  · intro x hx y hy h
    exact congrArg Subtype.val (show (⟨x,hx⟩ : interior K) = ⟨y,hy⟩ from ha.injective h)
  · have hcs : ContinuousOn s (interior K) := by
      intro x hx
      have h : DifferentiableAt ℝ s x := by
        simpa only [Pi.neg_def,neg_neg] using (hg x hx).differentiableAt.neg
      exact h.continuousAt.continuousWithinAt
    have hcw : ContinuousOn (fun x => W (p x)) (interior K) :=
      (continuousOn_const.add (hcp.norm.pow 2)).sqrt
    exact ((hcs.mul hcw).inv₀ fun x hx => (mul_pos (hs x hx) (W_pos _)).ne').aemeasurable
      isOpen_interior.measurableSet
  have hi : MeasurableSet (interior K) := isOpen_interior.measurableSet
  filter_upwards [ae_restrict_mem hi,
    (hl.mono interior_subset).ae_differentiableWithinAt (μ := volume) hi] with x hx hd
  have hn' : x ∈ interior (interior K) := by rwa [interior_interior]
  have hd' := hd.differentiableAt (isOpen_interior.mem_nhds hx)
  have hds : DifferentiableAt ℝ s x := by
    simpa only [Pi.neg_def,neg_neg] using (hg x hx).differentiableAt.neg
  have hdp : DifferentiableAt ℝ p x :=
    (hds.inv (hs x hx).ne').smul (differentiableAt_id.add hd')
  have hz := hdp.hasFDerivAt.hasFDerivWithinAt (s := interior K) |>.sub
    ((hasFDerivWithinAt_id (𝕜 := ℝ) x (interior K)).const_smul c)
  have hu' : Supports (envelope K) u (interior K) :=
    fun y hy z hz => hu y (interior_subset hy) z (interior_subset hz)
  obtain ⟨hb,_,_,hlower,_⟩ := metric_of_coordinate hn' hu' hsp (hs x hx) (hg x hx) hdp hd'
  refine ⟨hdp,?_,?_,hb,hlower⟩
  · simpa only [sub_add_cancel] using slope_deriv_pos hr hc hn' hz
  · exact symmetric_support_derivative hk.2.1 hk.2.2 hg (interior_subset hx)
      hdp.hasFDerivAt.hasFDerivWithinAt

end Crossing.Contact
end
