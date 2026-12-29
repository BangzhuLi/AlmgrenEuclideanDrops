module

public import Frontier.MovingPair
public import Frontier.ShortChord

@[expose] public section

/-! Local radial parametrization from a second supporting point and its
consequences for an optimal barycentric representation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {N : X → X} {y z u : X} {θ : ℝ}

/-- The scalar r is the inverse radial parameter. No bound on its derivatives
is assumed. Only the prescribed affine motion in the ambient space enters. -/
def RayChart (K : Set X) (N : X → X) (y z : X) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ w : X, ∃ (Y V : ℝ → X) (a : X) (r s : ℝ → ℝ) (b : ℝ),
    Y 0 = y ∧ r 0 = θ ∧ HasDerivAt V a 0 ∧ HasDerivAt s b 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), Outer K (Y t) (N (Y t)) ∧ HasDerivAt Y (V t) t ∧
      HasDerivAt r (s t) t ∧ r t • (Y t - z) = θ • (y-z) + t • w

theorem ray_velocity {Y : ℝ → X} {r : ℝ → ℝ} {v w : X} {l : ℝ}
    (hy : Y 0 = y) (hr : r 0 = θ) (hY : HasDerivAt Y v 0) (h' : HasDerivAt r l 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), r t • (Y t - z) = θ • (y-z) + t • w) :
    θ • v = w + l • (z-y) := by
  have hl := h'.smul (hY.sub_const z)
  have hu := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (θ • (y-z))
  have h := (hu.congr_of_eventuallyEq he).unique hl
  simp only [hy,hr,one_smul] at h
  rw [h]
  module

theorem gap_residual {x : X} {F : X → ℝ} (hx : F x ≤ -(‖x‖^2)/2) (u y : X) :
    obstacle y - (F x + inner ℝ u (y-x)) =
      ballGap (radius F (fun _ => u) x) u y := by
  rw [obstacle,ballGap,radius_sq hx,norm_add_sq_real,norm_add_sq_real,inner_sub_right,
    real_inner_comm u x, real_inner_comm u y]
  ring

variable [FiniteDimensional ℝ X] {x : X} {ι : Type*} [Fintype ι]

theorem moving_ray_upper (hk : IsCompact K) (hc : Convex ℝ K) (hx : x ∈ K)
    (wt : ι → ℝ) (p : ι → X) (hw : ∀ k, 0 < wt k) (hm : ∑ k, wt k = 1)
    (hp : ∀ k, p k ∈ K) (hbar : ∑ k, wt k • p k = x)
    (he : ∀ k, envelope K x + inner ℝ u (p k - x) = obstacle (p k))
    (i j : ι) (hij : i ≠ j)
    {Y : ℝ → X} {r : ℝ → ℝ} {w : X} (hr : r 0 = wt i) (h' : ContinuousAt r 0)
    (hnear : ∀ᶠ t in 𝓝 (0:ℝ), Y t ∈ K ∧
      r t • (Y t - p j) = wt i • (p i - p j) + t • w) :
    ∀ᶠ t in 𝓝 (0:ℝ), envelope K (x + t • w) ≤
      envelope K x + t * inner ℝ u w + r t * ballGap (radius (envelope K) (fun _ => u) x) u (Y t) := by
  have hlo : 0 < r 0 := by rw [hr]; exact hw i
  have hhi : r 0 < wt i + wt j := by rw [hr]; exact lt_add_of_pos_right _ (hw j)
  filter_upwards [hnear, h'.eventually (lt_mem_nhds hlo),
    h'.eventually (gt_mem_nhds hhi)] with t ht ht₁ ht₂
  have h := moving_pair hk hc wt p hw hm hp hbar he i j hij
    (le_of_lt (show 0 < r t from ht₁)) (le_of_lt (show r t < wt i + wt j from ht₂)) ht.1
  dsimp only at h
  rw [ht.2,add_sub_cancel_left,add_sub_cancel_left,real_inner_smul_right,
    gap_residual (envelope_le hk _ hx)] at h
  exact h

end Crossing.Contact
end
