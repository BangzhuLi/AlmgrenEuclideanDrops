module

public import Frontier.CollarWeighted
public import Frontier.EuclideanComparison

@[expose] public section

/-! Discharge of the scalar Hessian hypothesis by the proved contact
motion and trace inequalities. The only scale restriction concerns the
product of δ² and the Lipschitz bound for the support field. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

variable {A : ℝ}

def collarStationaryBound (a M A : ℝ) := |M| + |A| / (a/2)^3 + (a/2)⁻¹

theorem collar_stationary_law (h : StationaryGeometry g K b) :
    BoundaryLaw K (fun y => b - g y) := by
  obtain ⟨V,hv,ho⟩ := geometric_normal h
  obtain ⟨c,hp,hu⟩ := geometric_support_gap_of_stationary h
  obtain ⟨ρ,B,hρ,ht⟩ := geometric_tangent_graphs h ho
  obtain ⟨M,hA⟩ := geometry_atlas h hv ho hp hρ hu ht
  exact (atlas_to_charts hA).2

theorem collar_stationary_trace (hn : 1 ≤ n) (h : StationaryGeometry g K b)
    (hg : ConvexOn ℝ K g) (hm : ∀ y ∈ K, b - g y ≤ M)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (hδ : 0 < δ) (hreg : (B:ℝ) * δ^2 ≤ A)
    (ha : 0 < a) (hi : closedBall x a ⊆ K) :
    let p := slope (envelope K) u δ
    ∀ᵐ y ∂volume.restrict K, inverseCost (p y) (fderiv ℝ p y) ≤
      collarStationaryBound a M A := by
  intro p
  have hn' : 1 ≤ Module.finrank ℝ (Model.X n) := by
    simpa only [Model.X,finrank_euclideanSpace_fin] using hn
  let v := EuclideanSpace.basisFun (Fin n) ℝ ⟨0,hn⟩
  let w := x + a • v
  have hdist : dist x w = a := by
    rw [dist_comm,dist_eq_norm,show w - x = a • v by unfold w; abel,norm_smul,
      Real.norm_of_nonneg ha.le,show ‖v‖ = 1 from
        (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one _,mul_one]
  have hx := hi (mem_closedBall_self ha.le)
  have hw : w ∈ K := hi (by rw [mem_closedBall,dist_comm,hdist])
  have hxw : x ≠ w := dist_pos.mp (hdist.symm ▸ ha)
  have hf : ConcaveOn ℝ K (fun y => b - g y) := (concaveOn_const b h.1.2.1).sub hg
  have hfr : ∀ᵐ y ∂(volume : Measure (Model.X n)), y ∉ frontier K := by
    rw [ae_iff]
    simpa using h.1.2.1.addHaar_frontier volume
  filter_upwards [ae_restrict_mem h.1.1.measurableSet,ae_restrict_of_ae hfr,
    hl.ae_differentiableWithinAt (μ := volume) h.1.1.measurableSet] with y hy hnf hd
  have hy' : y ∈ interior K := by
    by_contra he
    exact hnf ⟨subset_closure hy,he⟩
  have hdu := hd.differentiableAt (mem_interior_iff_mem_nhds.mp hy')
  have hdp : DifferentiableAt ℝ p y := envelope_slope_differentiable h.1 hu hl hδ hy' hdu
  have hR := chord_bound (envelope_le h.1.1) (hu _ hy) hy hx hw
  rw [hdist] at hR
  have hR' := (half_pos ha).trans_le hR
  have hmot := motion_of_attained hu (envelope_le h.1.1) hl.continuousOn hy'
    hdu.hasFDerivAt hR' (envelope_attained h.1.1 hy) (collar_stationary_law h)
  have ht := upper_at hn' hx hw hxw h.1.1 hf hδ (envelope_le h.1.1) hu hl hy'
    (envelope_slope_gradient h.1 hu hl hδ hy') hdp hdu hmot
  let s := height (envelope K) δ y
  have hs : 0 < s := envelope_height_positive h.1 hδ hy
  have hsp : s • p y = y + u y := smul_inv_smul₀ hs.ne' _
  have hsq : s^2 + ‖y + u y‖^2 = radius (envelope K) u y ^ 2 + δ^2 := by
    have hh : s^2 = -2 * envelope K y - ‖y‖^2 + δ^2 :=
      Real.sq_sqrt (by nlinarith [envelope_le h.1.1 y hy])
    rw [hh,radius_sq (envelope_le h.1.1 y hy)]
    ring
  have hlow : a/2 ≤ s * W (p y) := by
    refine hR.trans (le_of_sq_le_sq ?_ (mul_pos hs (W_pos _)).le)
    rw [(scale_normal hs hR' hsq hsp).1]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hβ := inv_anti₀ (half_pos ha) hlow
  change LinearMap.trace ℝ (Model.X n) (fderiv ℝ (normal ∘ p) y).toLinearMap -
    (s * W (p y))⁻¹ ≤ b - g y + ((B:ℝ)/(dist x w/2)^3)*δ^2 at ht
  rw [hdist,fderiv_comp y (normal_deriv _).differentiableAt hdp,div_mul_eq_mul_div] at ht
  have hε := div_le_div_of_nonneg_right (hreg.trans (le_abs_self _))
    (pow_nonneg (half_pos ha).le 3)
  change inverseCost (p y) (fderiv ℝ p y) - (s * W (p y))⁻¹ ≤ _ at ht
  unfold collarStationaryBound
  linarith only [ht,hβ,hε,(hm y hy).trans (le_abs_self _)]

end Crossing.Contact
end
