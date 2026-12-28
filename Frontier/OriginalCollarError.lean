import Frontier.OriginalDefect
import Frontier.OriginalSlopeMetric
import Frontier.CollarWeighted

/-! Zero-scale comparison along the original graph for arbitrary targets. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}


variable {S : Model.X n → Model.X n} {g : Model.X n → ℝ} {r : ℝ}

theorem original_collar_error
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (ht : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u 0 x)
      (fderiv ℝ (slope (envelope K) u 0) x) ≤ C)
    (hS : LipschitzWith L S)
    (hT : ∀ x ∈ interior K, S (slope (envelope K) u 0 x) =
      W (slope (envelope K) u 0 x) • x)
    (hg : ∀ w, g w ∈ Icc (0:ℝ) 1)
    (hg' : ∀ w, ‖fderiv ℝ g w‖ ≤ 2 * Real.sqrt (g w)) :
    let p := slope (envelope K) u 0
    ∀ᵐ x ∂volume.restrict K, let y := gradient φ (p x)
      |g (y-x) * traceDiv (collarField ∘ p) x -
        collarDensity g y (gradient (dualValue φ) y) (S (gradient (dualValue φ) y))
          (fderiv ℝ S (gradient (dualValue φ) y)) (U y)| ≤
      collarErrorScale C (W (1/(2*c))) (W (1/(2*c))) *
        (Real.sqrt (J x) * Real.sqrt (g (y-x)) + J x) := by
  intro p
  obtain ⟨_,hpm,hsource,_,hslope⟩ := interior_slope_geometry hn hk hu hl
  have hym := (gradient_measurable φ).comp_aemeasurable hpm
  have hi' : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hess := ae_of_ae_map hpm (ht.forward_hessian.filter_mono hsource.ae_le)
  have hess' := ae_of_ae_map hym (ht.push.symm ▸ ht.inverse_hessian :
    ∀ᵐ y ∂(volume.restrict K).map (gradient φ ∘ p), HessianAt (dualValue φ) (U y) y)
  have hds : ∀ᵐ z ∂volume.restrict K, DifferentiableAt ℝ S (p z) := ae_of_ae_map hpm ((hS.ae_differentiableAt (μ := volume)).filter_mono hsource.ae_le)
  have hdu := hl.ae_differentiableWithinAt (μ := volume) hk.1.measurableSet
  filter_upwards [hi',hslope,ht.left,ht.jacobians,hd.controls,hd.nonneg,hess,hess',hds,hdu,htrace]
    with x hi hp' hleft hid hJ hj hH hU hds' hdu' ht'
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
  have hd₀ := hdu'.differentiableAt (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨hT₀,hT₁⟩ := collar_pair_deriv hpx hds' hT hi
  have hs := (interior_height_data hn hk hu hl).1 x hi
  have heq := (interior_radius_normal hn hk hu hl hi).2.1
  have hbound : (1:ℝ)/(2*c) ≤ W (1/(2*c)) := by
    apply le_of_sq_le_sq _ (W_pos _).le
    rw [W_sq,Real.norm_eq_abs,sq_abs]
    linarith only
  have h₀ : height (envelope K) 0 x ≤ W (1/(2*c)) :=
    (le_mul_of_one_le_right hs.le (collar_W_one _)).trans (heq.le.trans (ha.trans hbound))
  have hcoer (v) : ‖v‖^2 ≤ W (1/(2*c)) * inner ℝ (fderiv ℝ p x v) v := by
    have hq := original_slope_pos hn hk hu hl hi hd₀ v
    change ‖v‖^2 + inner ℝ (p x) v ^ 2 ≤ height (envelope K) 0 x * inner ℝ v (fderiv ℝ p x v) at hq
    rw [show inner ℝ v (fderiv ℝ p x v) = inner ℝ (fderiv ℝ p x v) v from
      real_inner_comm _ _] at hq
    exact ((le_add_of_nonneg_right (sq_nonneg (inner ℝ (p x) v))).trans hq).trans
      (mul_le_mul_of_nonneg_right h₀ (hu' v))
  rw [hy,collarTrace_eq hpx]
  have he := collar_weighted_error (a := W (1/(2*c))) (y := y) hsp hJ hT₁ hsg hu' ht' (W_pos (1/(2*c))).le hcoer
    hb hj (by rw [inv_inv]; exact ha.trans hbound) hg hg'
  simp only [hT₀] at he
  exact he

end Crossing.Contact
end
