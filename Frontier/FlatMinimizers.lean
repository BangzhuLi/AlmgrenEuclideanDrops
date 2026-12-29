module

public import Frontier.GeneralDrops
public import Frontier.FlatTranslations

@[expose] public section

/-! A pointwise description of the entire family of minimizers. -/
open Set MeasureTheory
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}

/-- A shift must leave g constant along every segment starting in the
closed minimizing body. Null changes to competitors are allowed. -/
theorem minimizer_iff_flat_translation (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K) (he : Model.adm v E) :
    Model.minimizer g v E ↔
    ∃ a ∈ flatTranslations g K, E =ᵐ[volume] ((fun z => z+a) '' K) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := minimizers_translate hn hv hg hm h
    exact ⟨a,(minimizing_translate_iff_flat hg hk hm he ha).mp h,ha⟩
  · rintro ⟨a,hflat,ha⟩
    exact (minimizing_translate_iff_flat hg hk hm he ha).mpr hflat

theorem exists_body_with_flat_classification (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      (0 ∈ flatTranslations g K ∧ Convex ℝ (flatTranslations g K) ∧
        IsClosed (flatTranslations g K) ∧ IsCompact (flatTranslations g K)) ∧
      ∀ E, Model.adm v E → (Model.minimizer g v E ↔
        ∃ a ∈ flatTranslations g K, E =ᵐ[volume] ((fun z => z+a) '' K)) := by
  obtain ⟨K,hk,hm,_⟩ := general_drops_at hn hv hg
  exact ⟨K,hk,hm,flatTranslations_geometry hg hk hm,fun _ he => minimizer_iff_flat_translation hn hv hg hk hm he⟩

end Crossing.Contact
end
