module

public import Frontier.DropBoundary
public import Frontier.MeasurableDrops
public import Frontier.GlobalDrops

@[expose] public section

/-! Paper I 5.1 and 1.1. The choice of body precedes all competitors.
The regularity assertion includes the original pressure equation and
a uniform positive lower bound on the shape operator. -/
open Set MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem convex_candidates {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g) :
    (∃ K, Model.convexMin g v K) ∧
    ∀ K, Model.convexMin g v K → dropBoundary g K ∧ Model.minimizer g v K := by
  obtain ⟨K,hK,_⟩ := exists_convex_min (by omega : 1 ≤ n) hv hg
  exact ⟨⟨K,hK⟩,fun _ hk =>
    ⟨convex_min_drop_boundary hn hv hg hk,convex_min_global hn hv hg hk⟩⟩

theorem drops {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      Model.profile g v = Model.energy g K ∧
      (∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
        Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
        (Model.energy g E < ⊤ → (Model.energy g K + (Model.bregman g K E : EReal) =
          Model.energy g E ↔ Model.translate K E)) ∧
        (Model.minimizer g v E ↔
          ∃ a ∈ flatTranslations g K, E =ᵐ[volume] ((fun z => z+a) '' K))) ∧
      (0 ∈ flatTranslations g K ∧ Convex ℝ (flatTranslations g K) ∧
        IsClosed (flatTranslations g K) ∧ IsCompact (flatTranslations g K)) ∧
      (StrictConvexOn ℝ univ g → ∀ E, Model.minimizer g v E → E =ᵐ[volume] K) ∧
      dropBoundary g K := by
  obtain ⟨K,hk,_⟩ := exists_convex_min (by omega : 1 ≤ n) hv hg
  have hm := convex_min_global hn hv hg hk
  refine ⟨K,hk.1,hm,minimizer_profile hm,?_,flatTranslations_geometry hg hk.1 hm,
    fun hs _ h => strict_global_unique hn hv hg hk hs h,convex_min_drop_boundary hn hv hg hk⟩
  intro E he hvol
  have h := measurable_bregman_and_equality hn hg hk.1 hm he hvol
  refine ⟨h.1,h.2,?_⟩
  constructor
  · intro hmin
    exact (minimizer_iff_flat_translation hn hv hg hk.1 hm hmin.1).mp hmin
  · rintro ⟨a,ha,hE⟩
    have hf : Model.perimeter E < ⊤ := by
      rw [perimeter_congr_ae hE,perimeter_translation]
      exact hm.1.2.1.2
    exact (minimizer_iff_flat_translation hn hv hg hk.1 hm
      (show Model.adm v E from ⟨hv,⟨he,hf⟩,hvol⟩)).mpr ⟨a,ha,hE⟩

end Crossing.Papers.EuclideanDrops
end
