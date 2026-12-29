module

public import Frontier.InteriorSlopes

@[expose] public section

/-! Topological propagation inside the essential convex hull. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem ae_support_contains (he : MeasurableSet E) :
    ∀ᵐ z ∂volume, z ∈ E → z ∈ (volume.restrict E).support :=
  (ae_restrict_iff' he).mp Measure.support_mem_ae

theorem hull_core_mass (he : MeasurableSet E) (hp : 0 < volume E) :
    (interior (convexHull ℝ (volume.restrict E).support) ∩ (volume.restrict E).support).Nonempty := by
  let K := convexHull ℝ (volume.restrict E).support
  have hc : Convex ℝ K := convex_convexHull _ _
  have ha : ∀ᵐ z ∂volume, z ∉ frontier K := ae_iff.mpr (by simpa using hc.addHaar_frontier volume)
  by_contra hn
  suffices he0 : ∀ᵐ z ∂volume, z ∉ E by
    exact hp.ne' (by simpa using ae_iff.mp he0)
  filter_upwards [ha,ae_support_contains he] with z hz hze
  intro h
  have hk : z ∈ K := subset_convexHull ℝ _ (hze h)
  exact hz ⟨subset_closure hk,fun hi => hn ⟨z,hi,hze h⟩⟩

theorem support_exclusion (h : ∃ r : ℝ, 0 < r ∧
    (volume (E ∩ ball y r) = 0 ∨ volume (Eᶜ ∩ ball y r) = 0)) :
    y ∉ ((volume.restrict E).support ∩ (volume.restrict Eᶜ).support) := by
  obtain ⟨r,hr,ho⟩ := h
  intro hy
  have hpos {A : Set (Model.X n)} (ha : y ∈ (volume.restrict A).support) :
      0 < volume (A ∩ ball y r) := by
    have ht := (Measure.mem_support_iff_forall y).mp ha (ball y r) (ball_mem_nhds y hr)
    rwa [Measure.restrict_apply measurableSet_ball,inter_comm] at ht
  exact ho.elim (hpos hy.1).ne' (hpos hy.2).ne'

/-- The supports cover the ambient space. A point in common would violate
the dichotomy. Connectedness forces the complement to be null on the core. -/
theorem ae_eq_closure_hull (he : MeasurableSet E) (hp : 0 < volume E)
    (h : ∀ y ∈ interior (convexHull ℝ (volume.restrict E).support),
      ∃ r : ℝ, 0 < r ∧ (volume (E ∩ ball y r) = 0 ∨ volume (Eᶜ ∩ ball y r) = 0)) :
    E =ᵐ[volume] closure (convexHull ℝ (volume.restrict E).support) := by
  let K := convexHull ℝ (volume.restrict E).support
  have hc : Convex ℝ K := convex_convexHull _ _
  have hu : interior K ⊆ (volume.restrict E).support ∪ (volume.restrict Eᶜ).support := by
    rw [← Measure.support_add,Measure.restrict_add_restrict_compl he,Measure.support_eq_univ]
    exact subset_univ _
  have hb (y : Model.X n) (hy : y ∈ interior K) : y ∉ (volume.restrict Eᶜ).support := by
    intro hm
    obtain ⟨z,hz,hz'⟩ := isPreconnected_closed_iff.mp hc.interior.isPreconnected _ _
      Measure.isClosed_support Measure.isClosed_support hu (hull_core_mass he hp) ⟨y,hy,hm⟩
    exact support_exclusion (h z hz) hz'
  have ha : ∀ᵐ z ∂volume, z ∉ frontier K := ae_iff.mpr (by simpa using hc.addHaar_frontier volume)
  filter_upwards [ha,ae_support_contains he,ae_support_contains he.compl] with z hz hz₁ hz₂
  apply propext
  exact ⟨fun h' => subset_closure (subset_convexHull ℝ _ (hz₁ h')),fun hk => by
    by_contra he'
    exact hb z (by by_contra hi; exact hz ⟨hk,hi⟩) (hz₂ he')⟩


end Crossing.Contact
end
