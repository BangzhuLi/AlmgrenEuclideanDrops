module

public import Frontier.GradientSequence
public import Frontier.InversePull
public import Frontier.ForwardApplied
public import Frontier.ForwardTrace
public import Frontier.InverseLimit

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis
open OAI.WeakMTWTransport

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {K E : Set X} {F f g φ Φ ψ : X → ℝ} {p Z : X → X} {L C R : ℝ≥0} {s : ℝ}
  {H U : X → X →L[ℝ] X}

section
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem forward_approx_ae {u : ℕ → X → ℝ}
    (hk : MeasurableSet K) (hp : LipschitzOnWith L p K)
    (ht : TransportConclusion μ K E p φ Φ ψ H U C R)
    (hu : GradientSequence Φ R u) :
    ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun j => gradient (u j) (p x)) atTop (𝓝 (gradient Φ (p x))) ∧
      Tendsto (fun j => fderiv ℝ (gradient (u j)) (p x)) atTop (𝓝 (H (p x))) := by
  have ha : ∀ᵐ y ∂(μ.restrict K).map p, HessianAt Φ (H y) y :=
    ht.source.ae_le ht.hessian.2
  exact ae_of_ae_map (hp.continuousOn.aemeasurable hk)
    (ha.mono fun y hy => hu.2 _ _ hy)

/-- The forward estimate for the actual potential. All approximation,
positivity and convergence statements are derived, with the same stress
coefficient for every approximating test. -/
theorem forward_transport_bound [μ.IsAddHaarMeasure] {A B T : ℝ}
    (hk : IsCompact K) (hc : Convex ℝ K) (hg : ContDiff ℝ 2 g)
    (hkB : ∀ x ∈ K, ‖x‖ ≤ T)
    (hp : LipschitzOnWith L p K)
    (ht : TransportConclusion μ K E p φ Φ ψ H U C R)
    (ha : ∀ᵐ x ∂μ.restrict K, ∃ (V D : Module.End ℝ X) (b : ℝ),
      Applied (fderiv ℝ p x).toLinearMap (H (p x)).toLinearMap V
        (fderiv ℝ Z x).toLinearMap D b (f x) s)
    (hstress : ∀ (ξ : X → X) (Q : ℝ) (J : ℝ≥0),
      LipschitzOnWith J ξ K → (∀ x ∈ K, ‖ξ x‖ ≤ Q) →
      IntegrableOn (pairing Z ξ f s) K μ ∧
      |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
        B * (A * Q)) :
    let M := fun x => (H (p x)).comp (fderiv ℝ p x)
    IntegrableOn (fun x => inner ℝ (gradient g x) (gradient Φ (p x) - x)) K μ ∧
    IntegrableOn (fun x => forwardWork Z f s x (M x)) K μ ∧
    (∫ x in K, forwardWork Z f s x (M x) - pairing Z id f s x ∂μ) - B * (A * (R + T)) ≤
      (∫ x in K, inner ℝ (gradient g x) (gradient Φ (p x) - x) ∂μ) := by
  obtain ⟨u,hu⟩ := convex_gradient_sequence ht.forward.1 ht.forward.2
  let V := fun j => gradient (u j)
  have hb (j : ℕ) (x : X) (hx : x ∈ K) : ‖V j (p x) - x‖ ≤ (R : ℝ) + T :=
    (norm_sub_le _ _).trans
      (add_le_add (gradient_norm_le_lip (hu.1 j).2.2 _) (hkB x hx))
  have hs := forward_stress_of_applied hk hc hg hstress hp ha
    (fun j => smooth_gradient_C1 (hu.1 j).1) hb
    (fun j => smooth_gradient_psd (hu.1 j).1 (hu.1 j).2.1)
    (forward_approx_ae hk.measurableSet hp ht hu)
  exact ⟨hs.1,hs.2.1,hs.2.2.2⟩
end

section
variable {n : ℕ} {E K : Set (Model.X n)} {p : Model.X n → Model.X n}
    {φ Φ ψ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- R22 inverse inequality after change of variables. The actual upper
bound comes from the variational definition of the competitor perimeter. -/
theorem inverse_transport_bound (hk : MeasurableSet K)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hp : LipschitzOnWith L p K)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R) :
    IntegrableOn (fun x => inverseCost (p x) (U (gradient Φ (p x)))) K volume ∧
    (∫ x in K, inverseCost (p x) (U (gradient Φ (p x)))) ≤ (Model.perimeter E).toReal := by
  obtain ⟨u,hu⟩ := convex_gradient_sequence ht.backward.1 ht.backward.2
  obtain ⟨hi,_,hb⟩ := inverse_perimeter_limit (p := gradient ψ) (U := U) he hf
    (fun j => smooth_gradient_C1 (hu.1 j).1)
    (fun j => Eventually.of_forall fun y => by
      obtain ⟨hs,hpos⟩ := smooth_gradient_psd (hu.1 j).1 (hu.1 j).2.1 y
      exact ⟨hs,fun v => by rw [real_inner_comm]; exact hpos v⟩)
    (ae_restrict_of_ae (ht.inverse_hessian.2.mono fun y hy => hu.2 y (U y) hy))
  obtain ⟨hi',heq⟩ := inverse_pull hk hp ht hi
  exact ⟨hi',heq.trans_le hb⟩
end

end Crossing.Contact
end
