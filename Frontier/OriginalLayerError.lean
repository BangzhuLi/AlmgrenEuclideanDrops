import Frontier.OriginalDefect

/-! Zero-scale comparison along the original graph for arbitrary targets. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}


theorem original_layer_error
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (ht : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u 0 x)
      (fderiv ℝ (slope (envelope K) u 0) x) ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ᵐ q ∂volume, DifferentiableAt ℝ σ q)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ σ q v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))
    (heq : ∀ x ∈ interior K, σ (slope (envelope K) u 0 x) = τ (x+t))
    (hτ : Differentiable ℝ τ)
    (h₀ : ∀ x y, |τ y - τ x| ≤ B * min 1 ‖y-x‖)
    (h₁ : ∀ x y, ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ B * min 1 ‖y-x‖) :
    let p := slope (envelope K) u 0
    ∀ᵐ x ∂volume.restrict K, let y := gradient φ (p x)
      |layerGraphDensity τ σ (dualValue φ) U y| ≤ layerPairConstant A B C (1/(2*c)) *
        (min 1 (‖y-x-t‖^2) + J x) := by
  intro p
  obtain ⟨_,hpm,hsource,_,hslope⟩ := interior_slope_geometry hn hk hu hl
  have hym := (gradient_measurable φ).comp_aemeasurable hpm
  have hi' : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hess := ae_of_ae_map hpm (ht.forward_hessian.filter_mono hsource.ae_le)
  have hess' := ae_of_ae_map hym (ht.push.symm ▸ ht.inverse_hessian :
    ∀ᵐ y ∂(volume.restrict K).map (gradient φ ∘ p), HessianAt (dualValue φ) (U y) y)
  have hds := ae_of_ae_map hpm (hσ.filter_mono hsource.ae_le)
  have hd' := ae_of_ae_map hpm (hD.filter_mono hsource.ae_le)
  filter_upwards [hi',hslope,ht.left,ht.jacobians,hd.controls,hd.nonneg,hess,hess',hds,hd',htrace]
    with x hi hp' hleft hid hJ hj hH hU hds' hD' ht'
  have hpx := hp'.1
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
  rw [layerGraphDensity,hy,show y-x-t = y-(x+t) by abel]
  refine layer_flux_paired hsp hJ hsg hU.2.2.2.1 hu' ht' hb hj
    (by rw [inv_inv]; exact ha) hA hB (norm_nonneg _) hD' ?_ ?_
  · rw [heq _ hi]
    exact h₀ _ _
  · rw [layer_graph_derivative hi heq hτ hds' hpx]
    let D := fderiv ℝ τ y - fderiv ℝ τ (x+t)
    change |D (normal (p x))| ≤ _
    rw [← Real.norm_eq_abs]
    exact (D.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_normal_lt_one _).le).trans (h₁ _ _))

end Crossing.Contact
end
