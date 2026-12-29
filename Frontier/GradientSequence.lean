module

public import Frontier.SmoothGradient
public import Frontier.RelativeMoll
public import Frontier.PotentialMoll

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

/-- The sequence is chosen before specifying an expansion point or a
representative of the Hessian field. -/
def GradientSequence (f : X → ℝ) (L : ℝ≥0) (u : ℕ → X → ℝ) : Prop :=
  (∀ j, ContDiff ℝ 2 (u j) ∧ ConvexOn ℝ univ (u j) ∧ LipschitzWith L (u j)) ∧
  ∀ x D, HessianAt f D x →
    Tendsto (fun j => gradient (u j) x) atTop (𝓝 (gradient f x)) ∧
    Tendsto (fun j => fderiv ℝ (gradient (u j)) x) atTop (𝓝 D)

/-- Only relative differentiability is needed for the Hessian limit. -/
theorem convex_gradient_sequence (hc : ConvexOn ℝ univ f) (hf : LipschitzWith L f) :
    ∃ u, GradientSequence f L u := by
  borelize X
  let μ : Measure X := Measure.addHaar
  obtain ⟨k,hk,hs,hpos,hm⟩ := exists_unit_kernel μ
  let r := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hrt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hr⟩
  let u := fun j => potentialMoll μ k f (r j)
  have hu j := smooth_potential_moll hf hc hk hs hpos hm (hr j)
  refine ⟨u, fun j => ⟨(hu j).1,(hu j).2.1,(hu j).2.2.1⟩,?_⟩
  intro x D hd
  have he (j : ℕ) : gradient (u j) = moll μ k (gradient f) (r j) := (hu j).2.2.2
  have ha : ∀ᵐ y ∂μ, y ∈ {z | DifferentiableAt ℝ f z} := hf.ae_differentiableAt
  obtain ⟨hv,hdv⟩ := moll_tendsto_within (gradient_measurable f)
    (gradient_norm_le_lip hf) ha hd.2.1 hk hs hpos hm
  simp only [he]
  exact ⟨hv.comp hrt,hdv.comp hrt⟩

end Crossing.Contact
end
