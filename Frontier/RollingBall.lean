module

public import Frontier.BodySupport
public import Frontier.RollingSupport

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

variable {c δ b : ℝ} {p u : Model.X n}

/-- A uniform lower bound on the tangential width at heights t².
The same constants work at all supporting directions. -/
def CapSpread (K : Set (Model.X n)) (b δ : ℝ) : Prop :=
  ∀ u e : Model.X n, ‖u‖ = 1 → ‖e‖ = 1 → inner ℝ u e = 0 →
    ∀ t : ℝ, 0 < t → t < δ → ∃ x ∈ K, ∃ y ∈ K,
      bodySupport K u - t^2 ≤ inner ℝ u x ∧ bodySupport K u - t^2 ≤ inner ℝ u y ∧
      b*t ≤ inner ℝ e (x-y)

/-- A uniform inner sphere at every contact, for every supporting normal. -/
def InnerSpheres (K : Set (Model.X n)) (r : ℝ) : Prop :=
  ∀ p u, Outer K p u → Metric.closedBall (p - r • u) r ⊆ K

theorem inner_spheres_of_support (hk : Model.body K) (hr : 0 < r)
    (hcv : ConvexOn ℝ univ (fun x => bodySupport K x - r * ‖x‖)) :
    InnerSpheres K r := by
  intro p u ho z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  apply mem_of_bodySupport hk
  intro v
  refine le_trans ?_ (rolling_support_contact hr hcv p u ho.2.1
    (le_bodySupport hk ho.1) (bodySupport_outer hk ho) v)
  have he := (real_inner_le_norm v (z - (p - r • u))).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [inner_sub_right, mul_comm] at he
  exact sub_le_iff_le_add'.mp he

/-- Test opposite cap points at the tilted normals u ± s e.
Choosing t = b s / 4 gives the coefficient b²/8. -/
theorem cap_spread_second_difference (hk : Model.body K) (hb : 0 < b)
    (hd : CapSpread K b δ) (u e : Model.X n)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : inner ℝ u e = 0)
    (s : ℝ) (hs : 0 < s) (hs' : s < 4 * δ / b) :
    b^2 / 8 * s^2 ≤ bodySupport K (u+s•e) + bodySupport K (u-s•e) - 2*bodySupport K u := by
  have ht : b*s/4 < δ := by linarith only [(lt_div_iff₀ hb).mp hs']
  obtain ⟨x,hx,y,hy,hx',hy',hxy⟩ := hd u e hu he hue (b*s/4) (by positivity) ht
  have hp := le_bodySupport hk hx (u+s•e)
  have hm := le_bodySupport hk hy (u-s•e)
  rw [inner_add_left,real_inner_smul_left] at hp
  rw [inner_sub_left,real_inner_smul_left] at hm
  rw [inner_sub_right] at hxy
  linarith only [hx',hy',hp,hm,mul_le_mul_of_nonneg_left hxy hs.le]

/-- The complete implication from directional cap width to a rolling ball.
It uses no a.e. second derivatives and no singular Hessian decomposition. -/
theorem inner_spheres_of_cap_spread (hk : Model.body K) (hb : 0 < b) (hd : 0 < δ)
    (hs : CapSpread K b δ) : ∃ r : ℝ, 0 < r ∧ InnerSpheres K r := by
  obtain ⟨r,hr,h⟩ := bodySupport_sub_ball hk (by positivity : 0 < b^2/8)
    (by positivity : 0 < 4 * δ / b) (cap_spread_second_difference hk hb hs)
  exact ⟨r,hr,inner_spheres_of_support hk hr h⟩

end Crossing.Contact
end
