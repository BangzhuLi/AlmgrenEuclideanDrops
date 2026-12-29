module

public import Frontier.HullPerimeter

@[expose] public section

/-! Euler equation on the boundary of every convex-class minimizer.
There is no stationarity, curvature or variation assumption on that minimizer. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

open MeasureTheory.Measure
variable {g : Model.X n → ℝ} {v : ℝ}

theorem rolling_perimeter_variation (hn : 1 ≤ n) :
    ∃ c, areaScale n c ∧ ∀ (K : Set (Model.X n)) (r : ℝ), Model.body K → 0 < r →
      InnerSpheres K r → ∀ ψ : Model.X n → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ →
      let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
      Tendsto (fun t => ((Model.perimeter (normalVariation K ψ t)).toReal -
        (Model.perimeter K).toReal) / t)
        (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ x, signedMean K x * ψ x ∂μ)) := by
  obtain ⟨c,hc⟩ := exists_areaScale hn
  exact ⟨c,hc,fun _ _ hk hr hs _ hψ hconc =>
    normalVariation_perimeter hn hk hr hs hc hψ hconc⟩

theorem convex_min_raw_variation (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    RawMeanZeroFirstVariation K g v := by
  obtain ⟨c,hc,h⟩ := rolling_perimeter_variation hn
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  exact raw_variation_of_perimeter hn hv hg hm hc (fun ψ hp ha _ => h K r hm.1 hr hs ψ hp ha)

theorem convex_min_prescribed_ae (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      signedMean K x + g x = surfacePressure K g :=
  convex_min_prescribed_of_raw_variation hn hv hg hm
    (convex_min_raw_variation hn hv hg hm)

/-- The model's divergence agrees with the pressure formula, at points
of ambient normal differentiability. -/
theorem convex_min_euler_ae (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      DifferentiableAt ℝ (gradient (signedSupport K)) x ∧
      Outer K x (gradient (signedSupport K) x) ∧
      Model.divField (Model.normal (signedSupport K)) x + g x = surfacePressure K g ∧
      Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ)) (𝓝 (surfacePressure K g - g x)) := by
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  filter_upwards [signedTrace_ae hn hm.1 hr hs,convex_min_prescribed_ae hn hv hg hm]
    with x hx he
  refine ⟨hx.1,hx.2.1,?_,?_⟩
  · rw [hx.2.2.2.1,he]
  · rw [← he,add_sub_cancel_right]
    exact hx.2.2.2.2

theorem exists_convex_min_euler (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.convexMin g v K ∧ Model.energy g K < ⊤ ∧
      (∃ r : ℝ, 0 < r ∧ InnerSpheres K r) ∧
      ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
        Model.divField (Model.normal (signedSupport K)) x + g x = surfacePressure K g := by
  obtain ⟨K,hm,hE⟩ := exists_convex_min hn hv hg
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  exact ⟨K,hm,hE,⟨r,hr,hs⟩,(convex_min_euler_ae hn hv hg hm).mono fun _ h => h.2.2.1⟩

end Crossing.Contact
end
