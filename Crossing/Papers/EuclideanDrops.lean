import Frontier.EuclideanComparison
import Frontier.FlatMinimizers
import Frontier.GlobalDrops
import Frontier.SharpExponent

/-! Paper I, R53. Each endpoint covers only the named mathematical component. -/
open Set MeasureTheory
noncomputable section
namespace Crossing.Papers.EuclideanDrops

theorem comparison (n : ℕ) : Model.comparison n :=
  Contact.euclidean_comparison n

theorem qualitative (n : ℕ) : Model.generalDrops n :=
  Contact.general_drops n

theorem optimal_transport_coefficient (n : ℕ) : Model.sharpCoefficient n :=
  Contact.sharp_coefficient n

/-- Equality classification and sharpness hold for one and the same body.
This statement makes no claim about the positive quadratic modulus. -/
theorem fixed_volume {n : ℕ} (hn : 2 ≤ n) {V : ℝ} (hv : 0 < V)
    {g : Model.X n → ℝ} (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g V K ∧
      (∀ E, Model.adm V E → Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
        (Model.energy g E < ⊤ → (Model.energy g K + (Model.bregman g K E : EReal) =
          Model.energy g E ↔ Model.translate K E))) ∧
      (∀ E, Model.adm V E → (Model.minimizer g V E ↔
        ∃ a ∈ Contact.flatTranslations g K, E =ᵐ[volume] ((fun z => z+a) '' K))) ∧
      (∀ p c : ℝ, 0 < p → p < 2 → 0 < c →
        ∃ E, Model.body E ∧ Model.adm V E ∧ IntegrableOn id E volume ∧
          Model.energy g E < ⊤ ∧ 0 < Model.asymmetry K E ∧
          Model.energy g E < Model.energy g K + (Model.bregman g K E : EReal) +
            ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) ∧
          Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p) := by
  obtain ⟨K,hk,hm,hcomp,_⟩ := Contact.general_drops_at hn hv hg
  exact ⟨K,hk,hm,hcomp,
    fun _ he => Contact.minimizer_iff_flat_translation hn hv hg hk hm he,
    fun _ _ hp hp2 hc => Contact.sharp_asymmetry_exponent hn hg hk hm hp hp2 hc⟩

end Crossing.Papers.EuclideanDrops
end
