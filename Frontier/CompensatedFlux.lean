import Frontier.SmoothFluxBound
import Frontier.FiniteInverse

/-! Compensated passage with a fixed scalar flux on an oriented boundary.
The assumptions on the boundary are stated separately from the inverse
gradient and the test. No convergence on the boundary is assumed. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {k : Model.X n → ℝ}
  {F : Model.X n × Model.X n → Model.X n} {q : ℕ → Model.X n → Model.X n}
  {p : Model.X n → Model.X n} {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {C A B R : ℝ}

/-- The upper budget on the regular integrand is retained. The inverse
trace is proved integrable on the whole target by perimeter exhaustion. -/
theorem FluxTest.passage (h : FluxTest F C A B) (hn : 1 ≤ n)
    (hs : FluxBoundary E σ) (hf : Model.finitePerimeter E)
    (hvol : volume E ≠ ⊤)
    (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    (hd : ∀ z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (F (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hq : ∀ i, ContDiff ℝ 1 (q i))
    (hsym : ∀ i y, (fderiv ℝ (q i) y).toLinearMap.IsSymmetric)
    (hp : ∀ i y v, 0 ≤ inner ℝ (fderiv ℝ (q i) y v) v)
    (ht : ∀ᵐ y ∂volume.restrict E, Tendsto (fun i => q i y) atTop (𝓝 (p y)) ∧
      Tendsto (fun i => fderiv ℝ (q i) y) atTop (𝓝 (U y))) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal C A
      (∫ z, k z.1 ∂σ) (fun y => inverseCost (p y) (U y))
      (fun y => fluxTrace F (p y) y (U y)) := by
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol⟩
  have hj := (inverse_perimeter_limit_finite hn hf hvol hq
    (fun i => Eventually.of_forall fun y => ⟨hsym i y,hp i y⟩) ht).1
  have hI (i : ℕ) := (inverse_perimeter_limit_finite (p := q i) (U := fderiv ℝ (q i))
    hn hf hvol (fun _ => hq i)
    (fun _ => Eventually.of_forall fun y => ⟨hsym i y,hp i y⟩)
    (Eventually.of_forall fun _ => ⟨tendsto_const_nhds,tendsto_const_nhds⟩)).1
  refine LayerFluxPair.limit (fun i => h.smooth_pair hs hf hk ha hd (hq i)
    (hsym i) (hp i) hvol (hI i)) hj ?_
  filter_upwards [ht] with y hy
  exact ⟨((inverseCost_continuous _).tendsto _).comp (hy.1.prodMk_nhds hy.2),
    fluxTrace_tendsto h.smooth hy.1 hy.2⟩

/-- General boundary weights are fixed along the sequence. In particular
the fields need not converge pointwise when evaluated on the boundary. -/
theorem compensated_flux_family (hn : 1 ≤ n)
    (hs : FluxBoundary E σ) (hf : Model.finitePerimeter E) (hvol : volume E ≠ ⊤)
    (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    {T : ℕ → Model.X n × Model.X n → Model.X n}
    (hT : ∀ j, FluxTest (T j) C A B)
    (hd : ∀ j z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (T j (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hq : ∀ i, ContDiff ℝ 1 (q i))
    (hsym : ∀ i y, (fderiv ℝ (q i) y).toLinearMap.IsSymmetric)
    (hp : ∀ i y v, 0 ≤ inner ℝ (fderiv ℝ (q i) y v) v)
    (ht : ∀ᵐ y ∂volume.restrict E, Tendsto (fun i => q i y) atTop (𝓝 (p y)) ∧
      Tendsto (fun i => fderiv ℝ (q i) y) atTop (𝓝 (U y)))
    {f : Model.X n → ℝ}
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => fluxTrace (T j) (p y) y (U y))
      atTop (𝓝 (f y))) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal C A
      (∫ z, k z.1 ∂σ) (fun y => inverseCost (p y) (U y)) f := by
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol⟩
  have hi j := (hT j).passage hn hs hf hvol hk ha (hd j) hq hsym hp ht
  exact LayerFluxPair.limit hi (hi 0).hint
    (hl.mono fun _ hy => ⟨tendsto_const_nhds,hy⟩)

end Crossing.Contact
end
