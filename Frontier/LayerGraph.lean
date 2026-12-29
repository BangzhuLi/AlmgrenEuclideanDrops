module

public import Frontier.LayerPoint
public import Frontier.CollarPaired

@[expose] public section

/-! The weighted trace comparison on the true transport graph.
The shift t is applied to the source before evaluating the target test. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}


def layerGraphDensity (τ σ ψ : Model.X n → ℝ)
    (U : Model.X n → Model.X n →L[ℝ] Model.X n) (y : Model.X n) :=
  layerFluxDensity τ y (gradient ψ y) (σ (gradient ψ y)) (fderiv ℝ σ (gradient ψ y)) (U y)

theorem layer_graph_derivative (hx : x ∈ interior K)
    (heq : ∀ x ∈ interior K, σ (p x) = τ (x+t)) (hτ : Differentiable ℝ τ)
    (hσ : DifferentiableAt ℝ σ (p x)) (hp : DifferentiableAt ℝ p x) (v : Model.X n) :
    fderiv ℝ σ (p x) (fderiv ℝ p x v) = fderiv ℝ τ (x+t) v := by
  have he : σ ∘ p =ᶠ[𝓝 x] (fun y => τ (y+t)) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact heq y hy
  have hd := (hτ (x+t)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const t)
  rw [ContinuousLinearMap.comp_id] at hd
  exact DFunLike.congr_fun ((hσ.hasFDerivAt.comp x hp.hasFDerivAt).unique
    (hd.congr_of_eventuallyEq he)) v

theorem layer_graph_error
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u δ x)
      (fderiv ℝ (slope (envelope K) u δ) x) ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ᵐ q ∂volume, DifferentiableAt ℝ σ q)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ σ q v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))
    (heq : ∀ x ∈ interior K, σ (slope (envelope K) u δ x) = τ (x+t))
    (hτ : Differentiable ℝ τ)
    (h₀ : ∀ x y, |τ y - τ x| ≤ B * min 1 ‖y-x‖)
    (h₁ : ∀ x y, ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ B * min 1 ‖y-x‖) :
    let p := slope (envelope K) u δ
    ∀ᵐ x ∂volume.restrict K, let y := gradient Φ (p x)
      |layerGraphDensity τ σ ψ U y| ≤ layerPairConstant A B C (W (1/(2*c))) *
        (min 1 (‖y-x-t‖^2) + J x) := by
  intro p
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hu hl
  have hpm := hp.continuousOn.aemeasurable (μ := volume) hk.1.measurableSet
  have hym := (gradient_measurable Φ).comp_aemeasurable hpm
  have hfr : ∀ᵐ x ∂(volume : Measure (Model.X n)), x ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  have hess : ∀ᵐ x ∂volume.restrict K, HessianAt Φ (H (p x)) (p x) :=
    ae_of_ae_map hpm (ht.hessian.2.filter_mono ht.source.ae_le)
  have hess' : ∀ᵐ x ∂volume.restrict K, HessianAt ψ (U (gradient Φ (p x))) (gradient Φ (p x)) :=
    ae_of_ae_map hym (by rw [ht.push]; exact ae_restrict_of_ae ht.inverse_hessian.2)
  have hds := ae_of_ae_map hpm (hσ.filter_mono ht.source.ae_le)
  have hd' := ae_of_ae_map hpm (hD.filter_mono ht.source.ae_le)
  filter_upwards [ae_restrict_mem hk.1.measurableSet,ae_restrict_of_ae hfr,ht.slope,
    ht.identities,hd.controls,hd.nonneg,hess,hess',hds,hd',htrace] with x hx hnf hp' hid hJ hj hH hU hds' hD' ht'
  have hi : x ∈ interior K := by
    by_contra h
    exact hnf ⟨subset_closure hx,h⟩
  have hpx : DifferentiableAt ℝ p x :=
    (hp'.1.hasFDerivAt (mem_interior_iff_mem_nhds.mp hi)).differentiableAt
  have hsg : (fderiv ℝ p x).toLinearMap.IsSymmetric :=
    symmetric_support_derivative hk.2.1 hk.2.2 (fun _ => envelope_slope_gradient hk hu hl hδ) hx hp'.1
  have hu' (v) : 0 ≤ inner ℝ (fderiv ℝ p x v) v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hp'.2 v hv).le
  have hsp := spectral_pair hsg hp'.2 hH.2.2.2.1 hH.2.2.1 hid.2.1
    (congrArg ContinuousLinearMap.toLinearMap hid.2.2)
  have hb := inv_pos.mpr (mul_pos (envelope_height_positive hk hδ hx) (W_pos (p x)))
  have ha := collar_scale hn hk hu hc hch hδ hδ' hi
  intro y
  have hy : gradient ψ y = p x := hid.1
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
