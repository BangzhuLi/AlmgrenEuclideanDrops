import Frontier.OrientedLoss
import Frontier.PhaseDensity
import Frontier.ReducedTilt

/-! At each reduced point the product of volumes of oppositely ordered
phases is negligible. Both sets may depend on the radius. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n} {ε : ℝ}

theorem ordered_pair_small (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ A B : Set (Model.X n),
      MeasurableSet A → MeasurableSet B →
      A ⊆ Eᶜ ∩ ball x (2*r) → B ⊆ E ∩ ball x (2*r) →
      (∀ z ∈ A, ∀ y ∈ B, inner ℝ (z - y) (outerNormal E x) ≤ 0) →
      volume.real A * volume.real B ≤ ε * (r^n)^2 := by
  let ω := volume.real (ball (0 : Model.X n) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  let L := 4^n * ω * 4
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [self_mem_nhdsWithin, reduced_tilt_mul_le hn he hv hx
    (show (0:ℝ) < 7 by norm_num) (div_pos hε hL)] with r hr hd
  change 0 < r at hr
  intro A B hmA hmB hA hB ho
  have hd' : ballTilt E x (outerNormal E x) (7*r) ≤ ε / L * r^(n-1) := hd
  have hh : ∀ z ∈ A, ∀ y ∈ B, dist y z < 4*r := by
    intro z hz y hy
    linarith [dist_triangle_right y z x,mem_ball.mp (hA hz).2,mem_ball.mp (hB hy).2]
  refine (oriented_phase_product hn he hv (by positivity : 0 < 4*r)
    (show 2*r + 4*r < 7*r by linarith) hmA hA (hB.trans inter_subset_left) hmB hh ho).trans ?_
  rw [volume_ball_power hn _ (by positivity),mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' (by positivity))
    (by positivity)).trans_eq ?_
  change 4^n * r^n * ω * (4*r * (ε / L * r^(n-1))) = _
  have hrp : r * r^(n-1) = r^n := by
    rw [← pow_succ',Nat.sub_add_cancel hn]
  calc
    _ = (ε/L*L) * r^n * (r*r^(n-1)) := by unfold L; ring
    _ = _ := by rw [div_mul_cancel₀ ε hL.ne',hrp]; ring

end Crossing.Contact
end
