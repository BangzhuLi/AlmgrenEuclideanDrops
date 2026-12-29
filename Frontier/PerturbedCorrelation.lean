module

public import Frontier.CorrelationGraphs
public import Frontier.ConvexFirstMoment
public import Frontier.SharpCoefficient
public import Frontier.UniformSupport

@[expose] public section

/-! A small strictly monotone perturbation of the source score yields
invertible transport plans. The error is uniform over all couplings. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {c : ℝ}

theorem sharpened_gradient (hg : ContDiff ℝ 2 g) (hc : 0 < c) :
    gradient (g + sharpQuadratic c) = fun x => gradient g x + c • x := by
  have h₁ := hg.differentiable (by norm_num)
  have h₂ := (sharpQuadratic_uniform (n := n) hc).2.1.differentiable (by simp)
  funext x
  apply ext_inner_right ℝ
  intro y
  rw [inner_add_left, ← show gradient (sharpQuadratic c) x = c • x by
    rw [sharpQuadratic_gradient]]
  simp only [inner_gradient_left, fderiv_add (h₁ x) (h₂ x)]
  rfl

theorem perturbed_maximizer (hg : ContDiff ℝ 2 g) (hcv : ConvexOn ℝ univ g)
    (hk : IsCompact K) (he : MeasurableSet E) (hm : volume E = volume K)
    (hi : IntegrableOn id E) (hc : 0 < c) :
    ∃ π, Model.coupling K E π ∧
      (∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
        ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1) ∧
      ∀ ρ, Model.coupling K E ρ →
        (∫ z, inner ℝ (gradient g z.1 + c • z.1) z.2 ∂ρ) ≤
          ∫ z, inner ℝ (gradient g z.1 + c • z.1) z.2 ∂π := by
  let f := g + sharpQuadratic c
  have hf : ConvexOn ℝ univ f := hcv.add (uniform_convex (sharpQuadratic_uniform hc))
  have heq : gradient f = fun x => gradient g x + c • x := sharpened_gradient hg hc
  obtain ⟨π,hπ,_,hmax⟩ := maximize_coupling_first_moment hf hk he hm hi
  have hopt : ∀ ρ, Model.coupling K E ρ →
      (∫ z, inner ℝ (gradient g z.1 + c • z.1) z.2 ∂ρ) ≤
        ∫ z, inner ℝ (gradient g z.1 + c • z.1) z.2 ∂π := by
    intro ρ hρ
    have h := hmax ρ hρ
    rw [(coupling_linear_identity hf hk he hi hρ).2,
      (coupling_linear_identity hf hk he hi hπ).2,heq] at h
    linarith only [h]
  refine ⟨π,hπ,?_,hopt⟩
  refine lifted_correlation_graphs (g := g) hk.measurableSet hπ
    (Crossing.Alex.gradient_measurable g) ?_ hc ?_ hopt
  · intro x _ y _
    exact OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hcv
      ((hg.differentiable (by norm_num)) x).hasFDerivAt _ (mem_univ _)
  · obtain ⟨B,hB⟩ := coupling_correlation_bound hf hk he hi
    have h := (hB π hπ).1
    rw [heq] at h
    exact h

theorem correlation_error_bound (hg : ConvexOn ℝ univ g)
    (hk : IsCompact K) (he : MeasurableSet E) (hi : IntegrableOn id E) :
    ∃ B : ℝ, 0 < B ∧ ∀ π, Model.coupling K E π → ∀ c : ℝ, 0 < c →
      |(∫ z, inner ℝ (gradient g z.1 + c • z.1) z.2 ∂π) -
        (∫ z, inner ℝ (gradient g z.1) z.2 ∂π)| ≤ c * B := by
  obtain ⟨B,hB⟩ := coupling_correlation_bound
    (uniform_convex (sharpQuadratic_uniform (by norm_num : (0:ℝ) < 1))) hk he hi
  rw [sharpQuadratic_gradient] at hB
  simp only [one_smul] at hB
  obtain ⟨_,hA⟩ := coupling_correlation_bound hg hk he hi
  refine ⟨|B|+1,by positivity,?_⟩
  intro π hπ c hc
  have hI := (hB π hπ).1
  simp only [inner_add_left, real_inner_smul_left]
  rw [integral_add (hA π hπ).1 (hI.const_mul c), add_sub_cancel_left,
    integral_const_mul, abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left ((hB π hπ).2.trans (by linarith [le_abs_self B])) hc.le

end Crossing.Contact
end
