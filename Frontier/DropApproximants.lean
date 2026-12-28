import Frontier.VaryingPotential
import Frontier.GradientLocalLimit
import Frontier.ConvexExistence
import Frontier.GraphCandidate

/-! Simultaneous smooth uniformly convex problems, before any target
is chosen. The coercivity moduli may tend to zero. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {k g : Model.X n → ℝ} {v : ℝ}

structure DropKernel (k : Model.X n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  small : Function.support k ⊆ ball 0 1
  nonneg : ∀ z, 0 ≤ k z
  mass : (∫ z, k z) = 1
  even : ∀ z, k (-z) = k z

theorem exists_dropKernel (n : ℕ) : ∃ k : Model.X n → ℝ, DropKernel k := by
  obtain ⟨k,hk,hs,hp,hm,he⟩ := exists_even_smooth_unit_kernel (volume : Measure (Model.X n))
  exact ⟨k,hk,hs,hp,hm,he⟩

structure DropSmoothing (g : Model.X n → ℝ) (f : ℕ → Model.X n → ℝ) : Prop where
  uniform : ∀ j, Model.uniform (f j) (2*dropScale j)
  majorant : ∀ j x, g x ≤ f j x
  values : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R)
  bounded : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ closedBall 0 R, ‖gradient g x‖ ≤ L) ∧
    ∀ j, ∀ x ∈ closedBall 0 R, ‖gradient (f j) x‖ ≤ L
  gradients : ∀ R : ℝ, Tendsto (fun j => ∫ x in closedBall (0 : Model.X n) R,
      ‖gradient (f j) x - gradient g x‖) atTop (𝓝 0)

theorem dropApprox_smoothing (hg : ConvexOn ℝ univ g) (hk : DropKernel k) :
    DropSmoothing g (dropApprox k g) := by
  have h := dropApprox_uniform hg hk.smooth hk.small hk.nonneg
  have hc := fun j => uniform_convex (h j)
  have hu := dropApprox_converges hg hk.smooth hk.small hk.nonneg hk.mass
  refine ⟨h,?_,hu,convex_family_gradient_bound hg hc hu,
    convex_family_gradient_L1 hg hc (fun j => (h j).2.1.of_le (by norm_num)) hu⟩
  intro j x
  exact (le_add_of_nonneg_right (mul_nonneg (dropScale_pos j).le (sq_nonneg _))).trans
    (dropApprox_ge hg hk.smooth hk.small hk.nonneg hk.mass hk.even j x)

theorem smooth_minimizing_bodies (hn : 2 ≤ n) (hv : 0 < v)
    {f : ℕ → Model.X n → ℝ} (h : DropSmoothing g f) :
    ∃ S : ℕ → Set (Model.X n), ∀ j,
      Model.convexMin (f j) v (S j) ∧ Model.stationary (f j) (S j) (surfacePressure (S j) (f j)) := by
  have hf := fun j => uniform_potential (h.uniform j)
  choose S hm _ using fun j => exists_convex_min (show 1 ≤ n by omega) hv (hf j)
  exact ⟨S,fun j => ⟨hm j,convex_min_stationary hn hv (hf j) (hm j) (h.uniform j).2.1⟩⟩

end Crossing.Contact
end
