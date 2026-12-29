module

public import Frontier.FatouBound
public import Frontier.InverseIntegral

@[expose] public section

/-! The singular part of a limiting derivative need not be measured or
assumed to vanish. Only an a.e. limit of two smooth fields enters. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E : Set (Model.X n)}

/-- R22 inverse perimeter estimate. The existence of the smooth approximating
gradients with the two limits is still required. No smoothness of E,
domination, integrability or trace of the limiting transport is assumed. -/
theorem inverse_perimeter_limit (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    {q : ℕ → Model.X n → Model.X n} {p : Model.X n → Model.X n}
    {U : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hq : ∀ j, ContDiff ℝ 1 (q j))
    (hs : ∀ j, ∀ᵐ y ∂volume.restrict E, (fderiv ℝ (q j) y).toLinearMap.IsSymmetric ∧
      ∀ v, 0 ≤ inner ℝ (fderiv ℝ (q j) y v) v)
    (ht : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => q j y) atTop (𝓝 (p y)) ∧
      Tendsto (fun j => fderiv ℝ (q j) y) atTop (𝓝 (U y))) :
    IntegrableOn (fun y => inverseCost (p y) (U y)) E volume ∧
    (∀ᵐ y ∂volume.restrict E, 0 ≤ inverseCost (p y) (U y)) ∧
    (∫ y in E, inverseCost (p y) (U y)) ≤ (Model.perimeter E).toReal := by
  have h j := inverse_test_integral he hf (hq j) (hs j)
  refine integral_limit_le_of_nonneg (fun j => (h j).1)
    (fun j => (h j).2.1) (fun j => (h j).2.2) ?_
  filter_upwards [ht] with y hy
  exact ((inverseCost_continuous _).tendsto _).comp (hy.1.prodMk_nhds hy.2)

end Crossing.Contact
end
