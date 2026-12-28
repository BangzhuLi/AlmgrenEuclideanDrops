import Frontier.RollingRadius
import Frontier.RollingBound
import Frontier.RollingTranslate
import Frontier.RollingCentres
import Frontier.RollingAtlas

/-! Paper I, Lemma 5.2. Uniform rolling, Minkowski decomposition
and tangent charts under the original family hypotheses. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

/-- One radius is fixed using only the dimension, volume, outer
radius and the common upper bound on the concentric triple ball.
Even the ball centre may vary after this choice. -/
theorem uniform_rolling_radius (hn : 2 ≤ n) (hv : 0 < v) (hR : 0 ≤ R) (hb : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (o : Model.X n) (g : Model.X n → ℝ) (K : Set (Model.X n)),
        ConvexOn ℝ univ g → (∀ x, 0 ≤ g x) → Model.convexMin g v K →
        K ⊆ closedBall o R → (∀ x ∈ closedBall o (3*R), g x ≤ B) → InnerSpheres K r := by
  obtain ⟨C,hC,hinner⟩ := common_inner_of_convex_min (show 1 ≤ n by omega) hv hR hb
  obtain ⟨r,hr,hroll⟩ := common_radius_of_inner_comparison hn hC
  refine ⟨r,hr,?_⟩
  intro o g K hc h₀ hm hs hB
  obtain ⟨hsub,f,hf,hmin,hbound⟩ := rolling_recenter_convex_min hR hc h₀ hm hs hB
  exact translate_back_inner_spheres (o := o)
    (hroll _ hmin.1 (hinner f _ hf hmin hsub hbound))

/-- The family can have any index type. Every boundary has an atlas
of tangent charts of common radius r/4 and gradient bound 18/r. -/
theorem uniform_rolling_family {ι : Type*} (hn : 2 ≤ n) (hv : 0 < v)
    (o : Model.X n) (g : ι → Model.X n → ℝ) (K : ι → Set (Model.X n))
    (hc : ∀ i, ConvexOn ℝ univ (g i)) (h₀ : ∀ i x, 0 ≤ g i x)
    (hm : ∀ i, Model.convexMin (g i) v (K i)) (hs : ∀ i, K i ⊆ closedBall o R)
    (hB : ∀ i, ∀ x ∈ closedBall o (3*R), g i x ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, InnerSpheres (K i) r ∧
      (∃ K₀ : Set (Model.X n), K₀.Nonempty ∧ IsCompact K₀ ∧ Convex ℝ K₀ ∧
        K i = K₀ + closedBall (0 : Model.X n) r) ∧ RollingAtlas (K i) r := by
  by_cases h : Nonempty ι
  · obtain ⟨j⟩ := h
    obtain ⟨p,hp⟩ := (hm j).1.2.2.mono interior_subset
    have hR : 0 ≤ R := dist_nonneg.trans (mem_closedBall.mp (hs j hp))
    have hb := (h₀ j o).trans (hB j o (mem_closedBall_self (by positivity)))
    obtain ⟨r,hr,hroll⟩ := uniform_rolling_radius hn hv hR hb
    refine ⟨r,hr,?_⟩
    intro i
    have hi := hroll o (g i) (K i) (hc i) (h₀ i) (hm i) (hs i) (hB i)
    exact ⟨hi,⟨rollingCentres (K i) r,
      minkowski_of_inner_spheres (by omega) (hm i).1 hr hi⟩,
      rolling_atlas_of_inner_spheres (by omega) (hm i).1 hr hi⟩
  exact ⟨1,one_pos,fun i => (h ⟨i⟩).elim⟩

end Crossing.Contact
end
