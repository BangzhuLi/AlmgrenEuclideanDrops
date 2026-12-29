module

public import Frontier.ModulusEquality
public import Frontier.FlatMinimizers

@[expose] public section

/-! Extend the Paper I bounds to the full measurable class. We only extract
finite perimeter in the finite-energy branch. In particular neither a finite
quadratic moment nor a growth bound on the centered residual is assumed. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {K E : Set (Model.X n)} {v m : ℝ}

theorem convexMin_of_body_minimizer (hk : Model.body K) (hm : Model.minimizer g v K) :
    Model.convexMin g v K :=
  ⟨hk, hm.1.2.2, fun _ he hvol =>
    hm.2.2.2 _ ⟨hm.1.1, ⟨he.1.measurableSet,body_perimeter_lt_top he⟩, hvol⟩⟩

theorem measurable_bregman_and_equality (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (he : MeasurableSet E) (hvol : volume E = ENNReal.ofReal v) :
    Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
    (Model.energy g E < ⊤ →
      (Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E ↔
        Model.translate K E)) := by
  rcases eq_or_lt_of_le (le_top : Model.energy g E ≤ ⊤) with ht | hf
  · exact ⟨le_top.trans_eq ht.symm, fun h => (h.ne ht).elim⟩
  have ha : Model.adm v E := ⟨hm.1.1, ⟨he,perimeter_lt_top_of_energy_lt_top hf⟩, hvol⟩
  have hc := convexMin_of_body_minimizer hk hm
  exact ⟨convex_min_bregman hn hm.1.1 hg hc ha,
    fun _ => convex_min_equality_iff_translate hn hm.1.1 hg hc ha hf⟩

theorem measurable_modulus_and_equality (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (h₀ : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K)))
    (he : MeasurableSet E) (hvol : volume E = ENNReal.ofReal v) :
    Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
      ≤ Model.energy g E ∧
    (Model.energy g E < ⊤ →
      (Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
        = Model.energy g E ↔
      ∃ a ∈ flatTranslations (modulusResidual g m (Model.center K)) K,
        E =ᵐ[volume] ((fun z => z+a) '' K))) := by
  rw [minimizer_profile hm]
  rcases eq_or_lt_of_le (le_top : Model.energy g E ≤ ⊤) with ht | hf
  · exact ⟨le_top.trans_eq ht.symm, fun h => (h.ne ht).elim⟩
  have ha : Model.adm v E := ⟨hm.1.1, ⟨he,perimeter_lt_top_of_energy_lt_top hf⟩, hvol⟩
  have hk' := convexMin_of_body_minimizer hk hm
  exact ⟨convex_min_modulus_bound hn hm.1.1 hg hk' ha h₀ hc,
    fun _ => convex_min_modulus_equality_iff hn hm.1.1 hg hk' ha hf h₀ hc⟩

end Crossing.Contact
end
