import Frontier.TangentGraphEuler

/-! Uniform C¹,¹ charts on the actual tangent hyperplanes.
The normal orientation follows the convex height convention. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

/-- The same radius is used in the tangent domain, the ambient
neighbourhood covered, and the vertical extent of the cylinder.
The height enters with a minus sign in chartSurface. -/
def RollingAtlas (K : Set (Model.X n)) (r : ℝ) : Prop :=
  ∀ p ∈ frontier K, ∃ u, ∃ hu : Outer K p u,
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    ConvexOn ℝ D U ∧ ContDiffOn ℝ 1 U D ∧ U 0 = 0 ∧ gradient U 0 = 0 ∧
    LipschitzOnWith (Real.toNNReal (18/r)) (gradient U) D ∧
    LipschitzOnWith 3 (chartSurface K p u) D ∧
    (∀ w ∈ D, chartSurface K p u w ∈ frontier K ∧ |U w| < r/4 ∧
      ∀ t : ℝ, |t| < r/4 →
        (p + (w : Model.X n) + t • u ∈ K ↔ t ≤ - U w) ∧
        (p + (w : Model.X n) + t • u ∈ frontier K ↔ t = - U w)) ∧
    ∀ y ∈ frontier K, y ∈ ball p (r/4) →
      chartCoordinate hu.2.1 (y-p) ∈ D ∧
      chartSurface K p u (chartCoordinate hu.2.1 (y-p)) = y

theorem rolling_atlas_of_inner_spheres (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) : RollingAtlas K r := by
  intro p hp
  obtain ⟨u,hu⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hp
  obtain ⟨hc,hd,h0,hg,hl⟩ := tangentHeight_regular hk hr hs hu
  obtain ⟨hmem,hlip,_⟩ := chartSurface_local hn hk hs hu hr
  refine ⟨u,hu,hc,hd,h0,hg,hl,hlip,?_,fun _ hy hb => chartSurface_inverse hk hs hu hr hy hb⟩
  intro w hw
  have horth : inner ℝ u (w : Model.X n) = 0 := w.2
  have hw' : ‖(w : Model.X n)‖ < r/4 := by
    rw [mem_ball,dist_zero_right] at hw
    exact hw
  exact ⟨hmem w hw,(rolling_chart hk hs hu hr).2.2.2.2.2.2 w horth hw'⟩

end Crossing.Contact
end
