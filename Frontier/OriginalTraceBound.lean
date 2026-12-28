import Frontier.InteriorUpper
import Frontier.InteriorSlope
import Frontier.CollarStationaryTrace

/-! Unregularized trace control on every stationary member.
The constant is independent of both the target and the support derivative. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


theorem original_stationary_trace (hn : 1 ≤ n) (h : StationaryGeometry g K b)
    (hg : ConvexOn ℝ K g) (hm : ∀ y ∈ K, b - g y ≤ M)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (ha : 0 < a) (hi : closedBall x a ⊆ K) :
    let p := slope (envelope K) u 0
    ∀ᵐ y ∂volume.restrict K, inverseCost (p y) (fderiv ℝ p y) ≤
      |M| + (a/2)⁻¹ := by
  intro p
  let v := EuclideanSpace.basisFun (Fin n) ℝ ⟨0,hn⟩
  let w := x + a • v
  have hdist : dist x w = a := by
    rw [dist_comm,dist_eq_norm,show w - x = a • v by unfold w; abel,norm_smul,
      Real.norm_of_nonneg ha.le,show ‖v‖ = 1 from
        (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one _,mul_one]
  have hx := hi (mem_closedBall_self ha.le)
  have hw : w ∈ K := hi (by rw [mem_closedBall,dist_comm,hdist])
  have hf : ConcaveOn ℝ K (fun y => b - g y) := (concaveOn_const b h.1.2.1).sub hg
  have hfr : ∀ᵐ y ∂(volume : Measure (Model.X n)), y ∉ frontier K := by
    rw [ae_iff]
    simpa using h.1.2.1.addHaar_frontier volume
  have hg₀ := (interior_slope_geometry hn h.1 hu hl).2.2.2.2
  filter_upwards [hg₀,ae_restrict_mem h.1.1.measurableSet,ae_restrict_of_ae hfr,
    hl.ae_differentiableWithinAt (μ := volume) h.1.1.measurableSet] with y hy₀ hy hnf hd
  have hy' : y ∈ interior K := by
    by_contra he
    exact hnf ⟨subset_closure hy,he⟩
  have hdu := hd.differentiableAt (mem_interior_iff_mem_nhds.mp hy')
  have hdp : DifferentiableAt ℝ p y := hy₀.1
  have hR := chord_bound (envelope_le h.1.1) (hu _ hy) hy hx hw
  rw [hdist] at hR
  have hβ := inv_anti₀ (half_pos ha) hR
  have ht := interior_upper_at hn h.1 hu hl (collar_stationary_law h) hf hy' hdu hdp
  change traceDiv (normal ∘ p) y - (radius (envelope K) u y)⁻¹ ≤ b - g y at ht
  unfold traceDiv at ht
  rw [fderiv_comp y (normal_deriv _).differentiableAt hdp] at ht
  change inverseCost (p y) (fderiv ℝ p y) - (radius (envelope K) u y)⁻¹ ≤ _ at ht
  change (radius (envelope K) u y)⁻¹ ≤ _ at hβ
  linarith only [ht,hβ,(hm y hy).trans (le_abs_self _)]

end Crossing.Contact
end
