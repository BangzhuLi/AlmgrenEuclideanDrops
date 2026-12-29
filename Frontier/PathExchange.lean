module

public import Frontier.Rewire
public import Frontier.Localization
public import Frontier.Cycles
public import LiMath.Measure.Plans

@[expose] public section

/-! A local competitor for each finite chain. Closing the chain cancels
the boundary terms in its first marginal. The uniform finite bound on the
density may depend on the chain and on the radius. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.OT
open LiMath.Measure.Plans
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure (X × X)} {f : X × X → ℝ} {Γ : Set (X × X)}

private theorem path_exchange
    (hf : Continuous f) (hb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C)
    (hscore : ∀ a b : Γ, f (b.val.1, a.val.2) = inner ℝ a.val.2 b.val.1)
    (Q : Γ → ℕ → Measure (X × X))
    (hQ : ∀ a n, IsProbabilityMeasure (Q a n))
    (hd : ∀ a n, ∃ c : ℝ≥0, Q a n ≤ c • π)
    (hl : ∀ a n, ∀ᵐ z ∂Q a n, dist z a.val < radius n)
    (a : Γ) (l : List Γ) (b : Γ) :
    ∃ A B : ℕ → Measure (X × X),
      (∀ n, IsFiniteMeasure (A n) ∧ IsFiniteMeasure (B n) ∧
        (∃ c : ℝ≥0, A n ≤ c • π) ∧
        (Q b n).map Prod.fst + (A n).map Prod.fst =
          (Q a n).map Prod.fst + (B n).map Prod.fst ∧
        (A n).map Prod.snd = (B n).map Prod.snd) ∧
      Tendsto (fun n => (∫ z, f z ∂B n) - ∫ z, f z ∂A n)
        atTop (𝓝 (Cycles.gain a l b.val.1)) := by
  have edge (i j : Γ) :
      Tendsto (fun n => (∫ z, f z ∂rewire (Q i n) (Q j n)) - ∫ z, f z ∂Q i n)
        atTop (𝓝 (inner ℝ i.val.2 (j.val.1 - i.val.1))) := by
    rw [inner_sub_right, ← hscore i j, ← hscore i i]
    exact (expectation_limit (fun n => rewire_near _ _ (hl i n) (hl j n)) hf hb).sub
      (expectation_limit (hl i) hf hb)
  induction l generalizing a with
  | nil =>
    refine ⟨Q a, fun n => rewire (Q a n) (Q b n), ?_, edge a b⟩
    intro n
    refine ⟨inferInstance, inferInstance, hd a n, ?_, (rewire_snd _ _).symm⟩
    rw [rewire_fst, add_comm]
  | cons w l ih =>
    obtain ⟨A, B, hadm, hlim⟩ := ih w
    have : ∀ n, IsFiniteMeasure (A n) := fun n => (hadm n).1
    have : ∀ n, IsFiniteMeasure (B n) := fun n => (hadm n).2.1
    let D (n : ℕ) := rewire (Q a n) (Q w n)
    refine ⟨fun n => Q a n + A n, fun n => D n + B n, ?_, ?_⟩
    · intro n
      obtain ⟨_, _, ⟨c, hA⟩, hfst, hsnd⟩ := hadm n
      obtain ⟨d, hd'⟩ := hd a n
      refine ⟨inferInstance, inferInstance, ⟨d+c, ?_⟩, ?_, ?_⟩
      · rw [add_smul]
        exact add_le_add hd' hA
      · unfold D
        rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
          rewire_fst, add_left_comm, hfst]
      · unfold D
        rw [Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd,
          rewire_snd, hsnd]
    · have hi (ρ : Measure (X × X)) [IsFiniteMeasure ρ] : Integrable f ρ := by
        obtain ⟨C, hC⟩ := hb
        exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all ρ hC)
      rw [Cycles.gain]
      apply Tendsto.congr' _ ((edge a w).add hlim)
      filter_upwards with n
      dsimp [D]
      rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
      ring

/-- A maximizing measure is cyclically monotone on any part of its
support where the payoff agrees with the inner product on all cross pairs. -/
theorem support_cyclic [IsProbabilityMeasure π]
    (hf : Continuous f) (hb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C)
    (hopt : ∀ ρ : Measure (X × X), IsProbabilityMeasure ρ →
      ρ.map Prod.fst = π.map Prod.fst → ρ.map Prod.snd = π.map Prod.snd →
      (∫ z, f z ∂ρ) ≤ ∫ z, f z ∂π)
    (hΓ : Γ ⊆ π.support)
    (hscore : ∀ a b : Γ, f (b.val.1, a.val.2) = inner ℝ a.val.2 b.val.1) :
    Cycles.Cyclic Γ := by
  choose Q hQ hd hl using fun (a : Γ) n => local_probability π (hΓ a.property) n
  intro a l
  obtain ⟨A, B, hadm, hlim⟩ := path_exchange hf hb hscore Q hQ hd hl a l a
  apply le_of_tendsto hlim
  filter_upwards with n
  obtain ⟨hA, hB, ⟨c, hdom⟩, hfst, hsnd⟩ := hadm n
  have := hQ a n
  exact sub_nonpos.mpr (exchange_le hf hb hopt hdom
    ((Measure.add_right_inj _ _ _).mp hfst) hsnd)

end Crossing.OT
