import Frontier.CompensatedFlux
import Frontier.PairedInverse
import Frontier.OrientedPerimeter
import Frontier.SpatialTrace

/-! Passage at the uncapped, paired inverse jet on a finite-volume
target. The inverse potential need not be globally Lipschitz. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {k : Model.X n → ℝ}
  {F : Model.X n × Model.X n → Model.X n}
  {T : ℕ → Model.X n × Model.X n → Model.X n}
  {ψ φ : Model.X n → ℝ}
  {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {C A B R : ℝ} {L : ℝ≥0} {f : Model.X n → ℝ}

theorem FluxTest.of_lipschitz (h : FluxTest F C A B) (hn : 1 ≤ n)
    (hs : FluxBoundary E σ) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    (hd : ∀ z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (F (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hψ : ConvexOn ℝ univ ψ) (hl : LipschitzWith L ψ)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal C A
      (∫ z, k z.1 ∂σ) (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => fluxTrace F (gradient ψ y) y (U y)) := by
  obtain ⟨u,hu⟩ := convex_gradient_sequence hψ hl
  refine h.passage hn hs he hv hk ha hd (q := fun i => gradient (u i))
    (fun i => smooth_gradient_C1 (hu.1 i).1) ?_ ?_ (hU.mono fun y hy => hu.2 y (U y) hy)
  · exact fun i y => (smooth_gradient_psd (hu.1 i).1 (hu.1 i).2.1 y).1
  intro i y v
  rw [real_inner_comm]
  exact (smooth_gradient_psd (hu.1 i).1 (hu.1 i).2.1 y).2 v

theorem FluxTest.of_paired (h : FluxTest F C A B) (hn : 1 ≤ n)
    (hs : FluxBoundary E σ) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    (hd : ∀ z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (F (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal C A
      (∫ z, k z.1 ∂σ) (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => fluxTrace F (gradient ψ y) y (U y)) := by
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hv⟩
  choose Ψ V hΨ hL hH hsame using fun j : ℕ => paired_inverse_cap he.1 hφ hpair hU j
  have h₁ j := h.of_lipschitz hn hs he hv hk ha hd (hΨ j) (hL j) (hH j)
  have hj := (paired_inverse_perimeter hn he hv hφ hpair hU).1
  refine LayerFluxPair.limit h₁ hj ?_
  filter_upwards [ae_all_iff.mpr hsame] with y hy
  have h₂ : ∀ᶠ j : ℕ in atTop, gradient (Ψ j) y = gradient ψ y ∧ V j y = U y := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖gradient ψ y‖)]
      with j hj
    exact hy j (by simpa only [NNReal.coe_natCast] using hj)
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h₂] with j hj
    rw [hj.1,hj.2]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₂] with j hj
  rw [hj.1,hj.2]

theorem flux_family_paired (hn : 1 ≤ n) (hs : FluxBoundary E σ)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hk : Measurable k)
    (ha : ∀ y, |k y| ≤ R) (hT : ∀ j, FluxTest (T j) C A B)
    (hd : ∀ j z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal C A
      (∫ z, k z.1 ∂σ) (fun y => inverseCost (gradient ψ y) (U y)) f := by
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hv⟩
  have h j := (hT j).of_paired hn hs he hv hk ha (hd j) hφ hpair hU
  exact LayerFluxPair.limit h (h 0).hint
    (hl.mono fun _ hy => ⟨tendsto_const_nhds,hy⟩)

end Crossing.Contact
end
