module

public import Frontier.Roof
public import Frontier.Slopes
public import Frontier.SourceAC
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.AEMeasurable

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {K : Set X}
    {p : X → X} {c : ℝ} {L : ℝ≥0} {f : X → ℝ}

/-- Strong support and Lipschitz regularity supply all local slope inputs.
The constant c is the lower curvature bound, independent of the notation
for the square-root parameter. -/
theorem slope_data
    (hk : MeasurableSet K) (hc : Convex ℝ K)
    (hl : LipschitzOnWith L p K) (hpos : 0 < c)
    (hs : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (p x - c • x) (y - x) ≤ f y) :
    InjOn p K ∧ AEMeasurable p (μ.restrict K) ∧ (μ.restrict K).map p ≪ μ ∧
    ∀ᵐ x ∂μ.restrict K, HasFDerivWithinAt p (fderiv ℝ p x) K x ∧
      ∀ v : X, v ≠ 0 → 0 < inner ℝ ((fderiv ℝ p x) v) v := by
  have hm := hl.continuousOn.aemeasurable (μ := μ) hk
  have ha : AntilipschitzWith (Real.toNNReal c⁻¹) (fun x : K => p x) := by
    simpa only [sub_add_cancel] using
      (slope_antilipschitz (z := fun x => p x - c • x) hs hpos)
  refine ⟨?_, hm, LiMath.Measure.Source.source_ac_of_antilipschitz hk hm ha, ?_⟩
  · intro x hx y hy he
    exact congrArg Subtype.val (show (⟨x,hx⟩ : K) = ⟨y,hy⟩ from ha.injective he)
  have hfr : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hc.addHaar_frontier μ
  filter_upwards [ae_restrict_mem hk, ae_restrict_of_ae hfr,
    hl.ae_differentiableWithinAt (μ := μ) hk] with x hx hnf hdx
  have hi : x ∈ interior K := by
    by_contra h
    exact hnf ⟨subset_closure hx, h⟩
  have hd := (hdx.differentiableAt (mem_interior_iff_mem_nhds.mp hi)).hasFDerivAt
  refine ⟨hd.hasFDerivWithinAt, ?_⟩
  have hz := hd.hasFDerivWithinAt (s := K) |>.sub
    ((hasFDerivWithinAt_id (𝕜 := ℝ) x K).const_smul c)
  simpa only [sub_add_cancel] using
    (slope_deriv_pos (z := fun x => p x - c • x) hs hpos hi hz)

end Crossing.Jacobian
