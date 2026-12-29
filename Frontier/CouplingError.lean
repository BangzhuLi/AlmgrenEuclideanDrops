module

public import Frontier.IntegratedStress
public import Frontier.GraphCoupling

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis

variable {n : ℕ} {τ : Measure (Model.X n)}
  {K E : Set (Model.X n)} {a b : Model.X n} {R : ℝ≥0} {l c B ρ : ℝ}
  {N : Model.X n → Model.X n} {g : Model.X n → ℝ}

/-- Uniform quadratic error for the variational perimeters. Each scale
produces an actual coupling with the prescribed marginals. -/
theorem coupling_error_of_atlas
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : volume K = volume E)
    (hn : 1 ≤ Module.finrank ℝ (Model.X n)) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hg : ContDiff ℝ 2 g) (hconv : ConvexOn ℝ K g)
    (hatlas : BoundaryAtlas K (fun x => l - g x) c B ρ)
    (hN : ContDiff ℝ 2 N) (houter : ∀ y v, Outer K y v → N y = v)
    (hgauss : SmoothGaussLaw K N volume τ) :
    Model.finitePerimeter K ∧ ∃ d : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
        -d * δ^2 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
          ∫ z, Model.linearCost g z ∂π := by
  let L := 2 * chartCost (Model.X n) c B ρ
  let m := dist a b / 2
  let C₀ := 1 / m^2
  let D₀ := (1 + (L:ℝ)) / m^3
  let A := (L:ℝ) / m^3
  let P := (Model.perimeter K).toReal
  have hτ := surface_finite_of_smooth hk hc hint hn houter hgauss
  have hG := gauss_of_smooth hk hc hint hN.continuous hτ hgauss
  obtain ⟨hfin,M,u,_,_,hl,hs,_,_,hδ⟩ := comparison_with_perimeter hk hc hint hf.1 hR
    hmass hn ha hb hab hg hconv hatlas hN houter hgauss
  obtain ⟨T,hT⟩ := hk.exists_bound_of_continuousOn (continuous_id (X := Model.X n)).continuousOn
  refine ⟨hfin,P * (C₀ + (D₀+C₀*M+A) * (R+T)),?_⟩
  intro δ hδpos
  let p := slope (envelope K) u δ
  obtain ⟨_,hm,hstress,C,φ,Φ,ψ,H,U,_,_,ht,_,hap⟩ := hδ δ hδpos
  obtain ⟨_,_,_,_,_,J,_,_,_,hp⟩ := coordinate_bounds hk hδpos (envelope_le hk) hs hl
  have hd := (hG _ (extension_lipschitz hk hs hl hδpos)).1
  obtain ⟨hi,hbnd⟩ := fixed_transport_bound hk hc hg hT he hf hp ht
    (hap.mono fun _ hx => ⟨_,hx.2.2⟩) hd hm hstress
  have hy : AEMeasurable (gradient Φ ∘ p) (volume.restrict K) :=
    (gradient_measurable Φ).comp_aemeasurable (hp.continuousOn.aemeasurable hk.measurableSet)
  obtain ⟨π,hπ,hiπ,heq⟩ := coupling_of_push hk hg hy ht.push hi
  refine ⟨π,hπ,hiπ,?_⟩
  rw [heq]
  refine le_trans (le_of_eq ?_) hbnd
  change -(P * (C₀ + (D₀+C₀*M+A) * (R+T))) * δ^2 =
    -(P * (C₀ * δ^2) + P * ((D₀+C₀*M+A) * δ^2 * (R+T)))
  ring

end Crossing.Contact
end
