module

public import Frontier.ForwardLimit

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {K : Set X} {F Z ξ : X → X} {f g : X → ℝ} {C L : ℝ≥0} {s Q l : ℝ}

/-- R22 forward estimate with the actual shift. The field p need only be
Lipschitz on the body. No sign condition on a stress pairing is assumed.
The approximants are required to have positive semidefinite derivatives
and the two specified limits at p(x). -/
theorem forward_stress_of_applied {p q : X → X} {V : ℕ → X → X}
    {H : X → X →L[ℝ] X} {A B : ℝ}
    (hk : IsCompact K) (hc : Convex ℝ K) (hg : ContDiff ℝ 2 g)
    (hstress : ∀ (ξ : X → X) (T : ℝ) (J : ℝ≥0),
      LipschitzOnWith J ξ K → (∀ x ∈ K, ‖ξ x‖ ≤ T) →
      IntegrableOn (pairing Z ξ f s) K μ ∧
      |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
        B * (A * T))
    (hp : LipschitzOnWith L p K)
    (ha : ∀ᵐ x ∂μ.restrict K, ∃ (U D : Module.End ℝ X) (b : ℝ),
      Applied (fderiv ℝ p x).toLinearMap (H (p x)).toLinearMap U
        (fderiv ℝ Z x).toLinearMap D b (f x) s)
    (hv : ∀ j, ContDiff ℝ 1 (V j))
    (hb : ∀ j x, x ∈ K → ‖V j (p x) - x‖ ≤ Q)
    (hs : ∀ j z, (fderiv ℝ (V j) z).toLinearMap.IsSymmetric ∧
      ∀ v, 0 ≤ inner ℝ v (fderiv ℝ (V j) z v))
    (ht : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j => V j (p x)) atTop (𝓝 (q (p x))) ∧
      Tendsto (fun j => fderiv ℝ (V j) (p x)) atTop (𝓝 (H (p x)))) :
    let M := fun x => (H (p x)).comp (fderiv ℝ p x)
    IntegrableOn (fun x => inner ℝ (gradient g x) (q (p x) - x)) K μ ∧
    IntegrableOn (fun x => forwardWork Z f s x (M x)) K μ ∧
    (∀ᵐ x ∂μ.restrict K, 0 ≤ forwardWork Z f s x (M x)) ∧
    (∫ x in K, forwardWork Z f s x (M x) - pairing Z id f s x ∂μ) - B * (A * Q) ≤
      (∫ x in K, inner ℝ (gradient g x) (q (p x) - x) ∂μ) := by
  intro M
  have hd := ae_diff_of_null_frontier hk.measurableSet (hc.addHaar_frontier μ) hp
  refine forward_stress_limit (Y := fun j => V j ∘ p) (y := q ∘ p) (M := M)
    hk hc hg hstress ?_ hb ?_ (ht.mono fun _ t => t.1) ?_
  · intro j
    obtain ⟨J,hJ⟩ := (hv j).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (hk.image_of_continuousOn hp.continuousOn)
    exact ⟨J * L,hJ.comp hp (mapsTo_image p K)⟩
  · intro j
    filter_upwards [hd,ha] with x hdx hax
    obtain ⟨U,D,b,ha'⟩ := hax
    rw [fderiv_comp x ((hv j).differentiable one_ne_zero _) hdx]
    exact ha'.2.2 _ (hs j (p x)).1 (hs j (p x)).2
  · filter_upwards [hd,ht] with x hdx htx
    have hcont : Continuous (fun T : X →L[ℝ] X => T.comp (fderiv ℝ p x)) :=
      continuous_id.clm_comp continuous_const
    refine ((hcont.tendsto _).comp htx.2).congr' ?_
    exact Eventually.of_forall fun j =>
      (fderiv_comp x ((hv j).differentiable one_ne_zero _) hdx).symm

end Crossing.Contact
end
