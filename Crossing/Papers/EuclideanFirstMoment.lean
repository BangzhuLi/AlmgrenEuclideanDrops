import Frontier.MeasurableDrops
import Frontier.GapRigidity
import Frontier.PlaneClassical
import Frontier.BregmanFirstMoment
import Frontier.StationaryFirstMoment

/-! Euclidean Drops. Joint statements for one minimizing body.
Plane regularity and positive curvature here are dimension-specific. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem first_moment {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g) {K : Set (Model.X n)}
    (hk : Model.body K) (hm : Model.minimizer g v K)
    {E : Set (Model.X n)} (he : Model.adm v E) (hi : IntegrableOn id E) :
    0 ≤ Model.gap g K E ∧ (Model.gap g K E = 0 ↔ Model.translate K E) ∧
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      Model.gap g K E = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, Model.linearCost g z ∂π := by
  have hc := convexMin_of_body_minimizer hk hm
  exact ⟨gap_nonneg_first_moment hn hv hg hc he hi,
    gap_zero_iff_translate hn hv hg hc he hi,
    gap_attained_first_moment hg.1 hk.1 he.2.1.1 (he.2.2.trans hm.1.2.2.symm) hi⟩

/-- Paper I 1.1 in dimension two. A Lipschitz Hessian on every
chart gives all the asserted subunit Hölder exponents. -/
theorem plane_drops {v : ℝ} (hv : 0 < v)
    {g : Model.X 2 → ℝ} (hg : Model.potential g) :
    ∃ K : Set (Model.X 2), Model.body K ∧ Model.minimizer g v K ∧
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
      ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p ∈ frontier K, ∃ u, Outer K p u ∧
        let D := ball (0 : tangentSpace u) (r/4)
        let U := tangentHeight K p u
        ContDiffOn ℝ 2 U D ∧
        (∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ (gradient U)) D) ∧
        (ContDiff ℝ ∞ g → ContDiffOn ℝ ∞ U D) ∧
        (∀ y ∈ ball p (r/4), y ∈ frontier K → ∃ w ∈ D, chartSurface K p u w = y) ∧
        ∀ w ∈ D, chartSurface K p u w ∈ frontier K ∧
          0 < traceDiv (graphSlopeFlux ∘ gradient U) w ∧
          traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
            surfacePressure K g := by
  obtain ⟨K,hk,_⟩ := exists_convex_min (by decide : 1 ≤ 2) hv hg
  have hm := convex_min_global le_rfl hv hg hk
  refine ⟨K,hk.1,hm,minimizer_profile hm,?_,flatTranslations_geometry hg hk.1 hm,
    fun hs _ h => strict_global_unique le_rfl hv hg hk hs h,convex_min_plane_classical hv hg hk⟩
  intro E he hvol
  have h := measurable_bregman_and_equality le_rfl hg hk.1 hm he hvol
  refine ⟨h.1,h.2,?_⟩
  constructor
  · intro hmin
    exact (minimizer_iff_flat_translation le_rfl hv hg hk.1 hm hmin.1).mp hmin
  · rintro ⟨a,ha,hE⟩
    have hf : Model.perimeter E < ⊤ := by
      rw [perimeter_congr_ae hE,perimeter_translation]
      exact hm.1.2.1.2
    exact (minimizer_iff_flat_translation le_rfl hv hg hk.1 hm
      (show Model.adm v E from ⟨hv,⟨he,hf⟩,hvol⟩)).mpr ⟨a,ha,hE⟩

end Crossing.Papers.EuclideanDrops
end
