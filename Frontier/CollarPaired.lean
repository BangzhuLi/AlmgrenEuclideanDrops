module

public import Frontier.CollarWeightedJet
public import Frontier.CollarPassage

@[expose] public section

/-! Transfer of the pointwise weighted error to the actual graph.
The needed source Hessian estimate is isolated as a scalar trace bound. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

open Crossing.MetricOT

theorem collar_pair_deriv (hp : DifferentiableAt ℝ p x)
    (hS : DifferentiableAt ℝ S (p x))
    (hT : ∀ y ∈ interior K, S (p y) = W (p y) • y)
    (hx : x ∈ interior K) :
    collarInverseValue (p x) (S (p x)) = x ∧
    (collarInverseD (p x) (S (p x)) (fderiv ℝ S (p x))).toLinearMap *
      (fderiv ℝ p x).toLinearMap = 1 := by
  have ht (v) (hv : v ∈ interior K) : collarInverseValue (p v) (S (p v)) = v := by
    rw [collarInverseValue,hT _ hv,reciprocalW,inv_smul_smul₀ (W_pos _).ne']
  have he : id =ᶠ[𝓝 x] (fun z => collarInverseValue z (S z)) ∘ p := by
    filter_upwards [isOpen_interior.mem_nhds hx] with v hv
    exact (ht _ hv).symm
  have h := ((collarInverse_deriv hS).comp x hp.hasFDerivAt).congr_of_eventuallyEq he
  exact ⟨ht _ hx,congrArg ContinuousLinearMap.toLinearMap (h.unique (hasFDerivAt_id x))⟩

theorem collar_paired_error
    (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u δ x)
      (fderiv ℝ (slope (envelope K) u δ) x) ≤ C)
    (hS : LipschitzWith (collarExtensionScale n c r) S)
    (hT : ∀ x ∈ interior K, S (slope (envelope K) u δ x) =
      W (slope (envelope K) u δ x) • x)
    (hg : ∀ w, g w ∈ Icc (0:ℝ) 1)
    (hg' : ∀ w, ‖fderiv ℝ g w‖ ≤ 2 * Real.sqrt (g w)) :
    let p := slope (envelope K) u δ
    ∀ᵐ x ∂volume.restrict K, let y := gradient Φ (p x)
      |g (y-x) * traceDiv (collarField ∘ p) x -
        collarDensity g y (gradient ψ y) (S (gradient ψ y))
          (fderiv ℝ S (gradient ψ y)) (U y)| ≤
      collarErrorScale C (W r) (W (1/(2*c))) *
        (Real.sqrt (J x) * Real.sqrt (g (y-x)) + J x) := by
  intro p
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hu hl
  have hpm := hp.continuousOn.aemeasurable (μ := volume) hk.1.measurableSet
  have hfr : ∀ᵐ x ∂(volume : Measure (Model.X n)), x ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  have hess : ∀ᵐ x ∂volume.restrict K, HessianAt Φ (H (p x)) (p x) :=
    ae_of_ae_map hpm (ht.hessian.2.filter_mono ht.source.ae_le)
  have hds : ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ S (p x) :=
    ae_of_ae_map hpm ((hS.ae_differentiableAt (μ := volume)).filter_mono ht.source.ae_le)
  filter_upwards [ae_restrict_mem hk.1.measurableSet,ae_restrict_of_ae hfr,ht.slope,
    ht.identities,hd.controls,hd.nonneg,hess,hds,htrace] with x hx hnf hp' hid hJ hj hH hds' ht'
  have hi : x ∈ interior K := by
    by_contra h
    exact hnf ⟨subset_closure hx,h⟩
  have hpx : DifferentiableAt ℝ p x :=
    (hp'.1.hasFDerivAt (mem_interior_iff_mem_nhds.mp hi)).differentiableAt
  obtain ⟨he,hD⟩ := collar_pair_deriv hpx hds' hT hi
  have hsg : (fderiv ℝ p x).toLinearMap.IsSymmetric :=
    symmetric_support_derivative hk.2.1 hk.2.2 (fun _ => envelope_slope_gradient hk hu hl hδ) hx hp'.1
  have hu' (v) : 0 ≤ inner ℝ (fderiv ℝ p x v) v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hp'.2 v hv).le
  have hcoe (v) : ‖v‖^2 ≤ W r * inner ℝ (fderiv ℝ p x v) v := by
    rw [← inv_mul_le_iff₀ (W_pos r),W,Real.norm_eq_abs,sq_abs]
    exact envelope_slope_deriv_lower hk hr hu hδ hδ' hi hpx v
  have hsp := spectral_pair hsg hp'.2 hH.2.2.2.1 hH.2.2.1 hid.2.1
    (congrArg ContinuousLinearMap.toLinearMap hid.2.2)
  have hb := inv_pos.mpr (mul_pos (envelope_height_positive hk hδ hx) (W_pos (p x)))
  have ha := collar_scale hn hk hu hc hch hδ hδ' hi
  have hh := collar_weighted_error (y := gradient Φ (p x)) hsp hJ hD hsg hu' ht'
    (W_pos r).le hcoe hb hj (a := W (1/(2*c))) (by rw [inv_inv]; exact ha) hg hg'
  intro y
  have hy : gradient ψ y = p x := hid.1
  rw [hy,collarTrace_eq hpx]
  simpa only [he] using hh

end Crossing.Contact
end
