module

public import Frontier.Model
public import LiMath.Analysis.ConvexHausdorff
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x : Model.X n} {E : ℕ → Set (Model.X n)}

/-- A convex set approximating a closed ball within less than its radius
must contain the center. Apply the nearest-point inequality in the direction
from the metric projection back to the missing center. -/
theorem mem_of_ball_approximation (hs : IsComplete S) (hn : S.Nonempty)
    (hc : Convex ℝ S) {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ closedBall x r, ∃ y ∈ S, dist y z < r) : x ∈ S :=
  LiMath.Analysis.mem_of_ball_approximation hs hn hc hr ha

/-- Hausdorff convergence of nonempty compact convex sets gives eventual
membership at every interior point, without an interior hypothesis on the limit. -/
theorem eventually_mem_of_hausdorff (hk : IsCompact K)
    (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hc : ∀ j, Convex ℝ (E j))
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0))
    (hx : x ∈ interior K) : ∀ᶠ j in atTop, x ∈ E j :=
  LiMath.Analysis.eventually_mem_of_hausdorff hk he hn hc hd hx

/-- A point outside a compact limit is eventually absent. Nonemptiness
excludes the convention that real Hausdorff distance to the empty set is zero. -/
theorem eventually_notMem_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0))
    (hx : x ∉ K) : ∀ᶠ j in atTop, x ∉ E j :=
  LiMath.Analysis.eventually_notMem_of_hausdorff hk hnk he hn hd hx

/-- Almost-everywhere stabilization suffices for the lower semicontinuity
interface, including limits of empty interior. -/
theorem ae_membership_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (hck : Convex ℝ K) (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hc : ∀ j, Convex ℝ (E j))
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K :=
  LiMath.Analysis.ae_membership_of_hausdorff volume hk hnk hck he hn hc hd

end Crossing.Contact
end
