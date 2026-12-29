module

public import Frontier.SlopePull
public import Frontier.SlopeRoot
public import Frontier.SlopeRate

@[expose] public section

/-! Interior displacement estimate for a smooth bounded scalar
weight. The slopes need to be bounded only on the test support. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

variable {u : Model.X n → Model.X n} {L₀ : ℝ≥0} {r δ P₀ v : ℝ}

def slopeRootScale (r b P₀ v : ℝ) : ℝ :=
  (4 * (heightScale r : ℝ) + 1) * slopeFactor r b + (W b ^ 3 * P₀ + v)

theorem smooth_core_displacement
    (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hl : LipschitzOnWith L₀ u K) (hs : Supports (envelope K) u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hper : (Model.perimeter E).toReal ≤ P₀) (hvol : volume.real E ≤ v)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hC : SlopeControl n (extensionScale n r) b s C) (hχ : SlopeCut χ b s)
    (hcore : ∀ x ∈ interior K, x ∈ tsupport V →
      let z := slope (envelope K) u δ x
      χ z = 1 ∧ fderiv ℝ χ z = 0 ∧ ‖z‖ ≤ b)
    (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hm : 0 < M)
    (hp : ∀ a, ‖displacementWeight V g a‖ ≤ M)
    (hp' : ∀ a, ‖fderiv ℝ (displacementWeight V g) a‖ ≤ M) :
    |∫ x in K, g (gradient Φ (slope (envelope K) u δ x) - x) * Model.divField V x| ≤
      C * M * d + n * M * (slopeRootScale r b P₀ v * Real.sqrt d) := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact he.measure_lt_top⟩
  have hL : 0 < heightScale r := by unfold heightScale; positivity
  have hb z (hz : z ∈ K) : height (envelope K) δ z ≤ (heightScale r : ℝ) := by
    rw [heightScale,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact envelope_height_upper hk hr hδ hδ' hz
  obtain ⟨T,hT,hinv,_,hj,hj',ha⟩ := regularized_target_inverse hk.1 hk.2.1 hk.2.2
    hδ (envelope_le hk.1) hs hl hL hb ht hd
  obtain ⟨_,_,_,_,_,_,_,_,_,hlip⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hs hl
  obtain ⟨hmeas,heq⟩ := slope_pair_integral hk.1 hlip.continuousOn ht hT hinv hV hg.continuous
  rw [heq]
  have hreg := hC.lip_pair hχ hm (displacementWeight_C1 hV hg) hp hp' he hf ht hd hT
  have hpos : ∀ᵐ y ∂volume.restrict E, 0 ≤ inverseCost (gradient ψ y) (U y) := by
    filter_upwards [ae_restrict_of_ae ht.inverse_hessian.2] with y hy
    exact inverse_cost_positive hy.2.2.2.1 (fun t => by rw [real_inner_comm]; exact hy.2.2.1 t)
  have ha' : 0 ≤ slopeFactor r b := by unfold slopeFactor; positivity
  have hv' : (volume.restrict E).real univ ≤ v := by
    simpa only [measureReal_def,Measure.restrict_apply_univ] using hvol
  have hbudget := integral_root_budget (heightScale r).coe_nonneg ha'
    (pow_nonneg (W_pos b).le 3) hj hd.inverse_integrable
    (ha.mono fun _ hy => hy.2.2.2.1) hpos
    (hj'.trans_le ((le_add_of_nonneg_left hd.inverse_nonneg).trans_eq hdef))
    ((sub_nonneg.mp hd.inverse_nonneg).trans hper) hv'
  have hle : inverseLoss E ψ U ≤ d :=
    (le_add_of_nonneg_right (integral_nonneg_of_ae hd.nonneg)).trans_eq hdef
  refine slope_pair_budget (by positivity) (mul_pos hC.pos hm).le hreg hle hmeas
    hbudget.1 hbudget.2 ?_
  refine slope_regular_error (β := fun x =>
      (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) hV hg hp' hm.le ht hT ha'
    (heightScale r).coe_nonneg ?_ ha
  intro x hx hvx
  obtain ⟨hx₁,hx₂,hx₃⟩ := hcore x hx hvx
  refine ⟨hx₁,hx₂,hx₃,?_⟩
  have hw := (envelope_weight_lower hk hr hδ hδ' (interior_subset hx) hx₃).2
  simpa only [slopeFactor,inv_inv] using inv_anti₀
    (show 0 < (Real.sqrt (1 + r^2) * Real.sqrt (1 + b^2))⁻¹ by positivity) hw

end Crossing.Contact
end
