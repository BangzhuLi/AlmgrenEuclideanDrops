import Frontier.OriginalPassage
import Frontier.EuclideanComparison
import Frontier.ApproxCoupling

/-! The source is chosen before the target. The weighted inverse
inequality and compensated passage hold for every true paired jet. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p u : Model.X n → Model.X n}
  {φ g : Model.X n → ℝ} {a : ℝ} {L : ℝ≥0}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

def OriginalDeficit (g : Model.X n → ℝ) (K E : Set (Model.X n)) (u : Model.X n → Model.X n)
    (φ : Model.X n → ℝ) (H U : Model.X n → Model.X n →L[ℝ] Model.X n) : Prop :=
  let p := slope (envelope K) u 0
  let b := fun x => (radius (envelope K) u x)⁻¹
  IntegrableOn (weightedInverseTrace p H b) K volume ∧
  0 ≤ inverseLoss E (dualValue φ) U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
  0 ≤ reducedInverseDeficit K E p (dualValue φ) H U b ∧
  reducedInverseDeficit K E p (dualValue φ) H U b ≤ graphDeficit g K E (gradient φ ∘ p)

def AdmitsOriginalPair (g : Model.X n → ℝ) (K : Set (Model.X n))
    (u : Model.X n → Model.X n) : Prop :=
  let p := slope (envelope K) u 0
  AEMeasurable p (volume.restrict K) ∧
  ∀ E : Set (Model.X n), Model.finitePerimeter E → volume E = volume K →
    (∃ φ H U, ZeroScalePair K E p φ H U) ∧ (∃! μ, IsPerimeterMeasure E μ) ∧
    ∀ φ H U, ZeroScalePair K E p φ H U →
      InversePassage E (dualValue φ) U ∧ (IntegrableOn id E → OriginalDeficit g K E u φ H U)

theorem stationary_original_pair (hn : 1 ≤ n) (h : StationaryGeometry g K a)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ K g) :
    ∃ (L : ℝ≥0) (u : Model.X n → Model.X n), LipschitzOnWith L u K ∧
      Supports (envelope K) u K ∧ AdmitsOriginalPair g K u := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN,ho⟩ := geometric_normal h
  obtain ⟨c,hc₀,hd⟩ := geometric_support_gap_of_stationary h
  obtain ⟨ρ,B,hρ,ht⟩ := geometric_tangent_graphs h ho
  obtain ⟨M,hA⟩ := geometry_atlas h hN ho hc₀ hρ hd ht
  obtain ⟨hchart,hlaw⟩ := atlas_to_charts hA
  obtain ⟨hk,hconv,hi⟩ := h.1
  have hsc := strict_of_support_gap hk.isClosed hconv hi hc₀ hd
  obtain ⟨u,hl,hu⟩ := field_of_slope_bound hk hconv hi (slope_of_charts hk hconv hchart)
  obtain ⟨_,hp,ha,_⟩ := interior_slope_geometry hn h.1 hu hl
  refine ⟨_,u,hl,hu,hp,?_⟩
  intro E he hv
  have hvol := hv.trans_ne hk.measure_lt_top.ne
  refine ⟨exists_zero_scale_pair hn h.1 hu hl hsc he.1 hv,
    exists_unique_perimeterMeasure hn he hvol,?_⟩
  intro φ H U hpair
  refine ⟨hpair.passage hn he hvol ha,?_⟩
  intro hE
  exact zero_scale_paired_deficit_of_moment hn h.1 hu hl hsc hN ho hlaw hg hc
    he hvol hpair.convex hE hpair.inverse_hessian hpair.forward_field
    hpair.forward_hessian hpair.push hpair.left

end Crossing.Contact
end
