import Frontier.OriginalDefect

/-! Zero-scale comparison along the original graph at a unit boundary test. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}


theorem original_inverse_on_graph
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (ht : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u 0 x)
      (fderiv ℝ (slope (envelope K) u 0) x) ≤ C) :
    let p := slope (envelope K) u 0
    ∀ᵐ x ∂volume.restrict K, let y := gradient φ (p x)
      |inverseCost (gradient (dualValue φ) y) (U y)| ≤
        layerPairConstant 0 1 C (1/(2*c)) * (1 + J x) := by
  intro p
  obtain ⟨_,hpm,hsource,_,hslope⟩ := interior_slope_geometry hn hk hu hl
  have hym := (gradient_measurable φ).comp_aemeasurable hpm
  have hi' : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hess := ae_of_ae_map hpm (ht.forward_hessian.filter_mono hsource.ae_le)
  have hess' := ae_of_ae_map hym (ht.push.symm ▸ ht.inverse_hessian :
    ∀ᵐ y ∂(volume.restrict K).map (gradient φ ∘ p), HessianAt (dualValue φ) (U y) y)
  filter_upwards [hi',hslope,ht.left,ht.jacobians,hd.controls,hd.nonneg,hess,hess',htrace]
    with x hi hp' hleft hid hJ hj hH hU ht'
  have hsg := hp'.2.2.1
  have hu' (v) : 0 ≤ inner ℝ (fderiv ℝ p x v) v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hp'.2.1 v hv).le
  have hsp := spectral_pair hsg hp'.2.1 hH.2.2.2.1 hH.2.2.1 hid.1
    (congrArg ContinuousLinearMap.toLinearMap hid.2)
  have hb := inv_pos.mpr (interior_radius_normal hn hk hu hl hi).1
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ha := envelope_radius_le hk.1 hk.2.1 hi (hu _ (interior_subset hi)) hc hch
  intro y
  have hy : gradient (dualValue φ) y = p x := hleft
  rw [hy]
  have htst := layer_flux_paired (τ := fun _ => 1) (s := 0) (D := 0) (y := y)
    (q := p x) (U := U y) (a := 1/(2*c)) hsp hJ hsg hU.2.2.2.1 hu' ht' hb hj
    (by rw [inv_inv];exact ha) (le_refl (0:ℝ)) zero_le_one zero_le_one
    (by intro; simp) (by simp) (by simp)
  simpa [layerFluxDensity] using htst

end Crossing.Contact
end
