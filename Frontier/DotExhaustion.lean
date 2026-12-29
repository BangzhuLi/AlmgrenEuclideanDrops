module

public import Frontier.DotBounded
public import Frontier.GraphExhaustion

@[expose] public section

/-! A finite optimizing plan with absolutely continuous marginals is
bi-deterministic even if the unbounded marginal has infinite variance. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.OT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure (X × X)}

theorem DotOptimal.graphs [IsFiniteMeasure π] (h : DotOptimal π)
    (μ : Measure X) [μ.IsAddHaarMeasure]
    (h₁ : π.map Prod.fst ≪ μ) (h₂ : π.map Prod.snd ≪ μ) :
    ∃ T S : X → X, Measurable T ∧ Measurable S ∧
      ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1 := by
  let U (n : ℕ) := {z : X × X | ‖z.1‖ ≤ n ∧ ‖z.2‖ ≤ n}
  have hu (n : ℕ) : MeasurableSet (U n) :=
    (measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  have hall (z : X × X) : ∀ᶠ n in atTop, z ∈ U n := by
    obtain ⟨N,hN⟩ := exists_nat_gt (max ‖z.1‖ ‖z.2‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact max_le_iff.mp (hN.le.trans (Nat.cast_le.mpr hn))
  have hpart (n : ℕ) : ∃ T S : X → X, Measurable T ∧ Measurable S ∧
      ∀ᵐ z ∂π.restrict (U n), T z.1 = z.2 ∧ S z.2 = z.1 := by
    refine (h.restrict (hu n)).bounded_graphs (C := n) (R := n) μ
      ((Measure.absolutelyContinuous_of_le (Measure.map_mono restrict_le_self measurable_fst)).trans h₁)
      ((Measure.absolutelyContinuous_of_le (Measure.map_mono restrict_le_self measurable_snd)).trans h₂)
      ?_ ?_
    · refine (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_le measurable_id.norm measurable_const)).mpr ?_
      filter_upwards [ae_restrict_mem (μ := π) (hu n)] with z hz
      exact_mod_cast hz.1
    · refine (ae_map_iff measurable_snd.aemeasurable
        (measurableSet_le measurable_id.norm measurable_const)).mpr ?_
      filter_upwards [ae_restrict_mem (μ := π) (hu n)] with z hz
      exact_mod_cast hz.2
  choose T S hT hS hTS using hpart
  obtain ⟨F,hF,hf⟩ := graph_of_restricted_graphs (p := Prod.fst) (q := Prod.snd) (π := π)
    hu hall (fun n => ⟨T n,hT n,(hTS n).mono fun _ hz => hz.1⟩)
  obtain ⟨G,hG,hg⟩ := graph_of_restricted_graphs (p := Prod.snd) (q := Prod.fst) (π := π)
    hu hall (fun n => ⟨S n,hS n,(hTS n).mono fun _ hz => hz.2⟩)
  exact ⟨F,G,hF,hG,hf.and hg⟩

end Crossing.OT
end
