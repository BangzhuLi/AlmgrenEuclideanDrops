module

public import Frontier.SupportFrontier
public import LiMath.Analysis.Beta

@[expose] public section

/-! R22 §4. Uniform estimates from a single fixed chord. -/
open Set
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {K : Set X} {F : X → ℝ} {u : X → X}
  {δ m : ℝ} {L : ℝ≥0} {y z : X}

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem radius_on_obstacle (h : F y = obstacle y) (u : X → X) :
    radius F u y = ‖y + u y‖ := by
  unfold radius
  rw [h,obstacle,show ‖y+u y‖^2 - 2 * (-(‖y‖^2)/2) - ‖y‖^2 = ‖y+u y‖^2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem radius_lip_on_obstacle (hL : LipschitzOnWith L u K)
    (hy : y ∈ K) (hz : z ∈ K) (h₁ : F y = obstacle y) (h₂ : F z = obstacle z) :
    |radius F u y - radius F u z| ≤ (1 + (L:ℝ)) * dist y z := by
  rw [radius_on_obstacle h₁,radius_on_obstacle h₂]
  calc
    _ ≤ ‖y+u y - (z+u z)‖ := abs_norm_sub_norm_le _ _
    _ = ‖(y-z)+(u y-u z)‖ := by congr 1; abel
    _ ≤ ‖y-z‖ + ‖u y-u z‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [← dist_eq_norm,← dist_eq_norm,add_mul,one_mul]
      exact add_le_add le_rfl (hL.dist_le_mul _ hy _ hz)

def boundaryFactor (F : X → ℝ) (u : X → X) (δ : ℝ) (x : X) :=
  radialFactor δ (radius F u x)

omit [FiniteDimensional ℝ X] in
theorem normal_on_obstacle (hs : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2) (hy : y ∈ K) (hf : F y = obstacle y)
    (hR : 0 < radius F u y) (hδ : 0 < δ) :
    ∃ n, Outer K y n ∧ normal (slope F u δ y) = boundaryFactor F u δ y • n := by
  have hz : slack F u y y = 0 := by
    rw [slack,sub_self,inner_zero_right,hf,obstacle]
    ring
  refine ⟨_,radial_outer hs hm hy hy hz hR,?_⟩
  have ht : height F δ y = δ := by
    rw [height,hf,obstacle,show -2 * (-(‖y‖^2)/2) - ‖y‖^2 + δ^2 = δ^2 by ring,
      Real.sqrt_sq hδ.le]
  have hsum : δ^2 + ‖y+u y‖^2 = radius F u y ^ 2 + δ^2 := by
    rw [radius_on_obstacle hf,add_comm]
  have hp : δ • slope F u δ y = y + u y := by
    rw [Crossing.Jacobian.slope,ht,smul_inv_smul₀ hδ.ne']
  obtain ⟨he,hn⟩ := scale_normal hδ hR hsum hp
  have hpos := mul_pos hδ (W_pos (slope F u δ y))
  rw [hn,boundaryFactor,radialFactor,← he,Real.sqrt_sq hpos.le]

/-- Uniform trace control at every boundary point. The Lipschitz estimate
uses the ambient distance, and no differentiability of the slopes. -/
theorem boundary_factor_bounds {a b : X} {N : X → X}
    (hk : IsCompact K) (hc : StrictConvex ℝ K)
    (hs : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hN : ∀ y n, Outer K y n → N y = n)
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (hδ : 0 < δ) :
    let m := dist a b / 2
    let β := boundaryFactor (envelope K) u δ
    let Z := normal ∘ slope (envelope K) u δ
    (∀ y ∈ frontier K, Z y = β y • N y) ∧
    (∀ y ∈ frontier K, |1 - β y| ≤ δ^2 / m^2) ∧
    (∀ y ∈ frontier K, ∀ z ∈ frontier K,
      |β y - β z| ≤ (δ^2 / m^3 * (1 + (L:ℝ))) * dist y z) := by
  intro m β Z
  have hm : 0 < m := half_pos (dist_pos.mpr hab)
  have hR (x : X) (hx : x ∈ frontier K) : m ≤ radius (envelope K) u x :=
    chord_bound (envelope_le hk) (hs x (hk.isClosed.frontier_subset hx))
      (hk.isClosed.frontier_subset hx) ha hb
  refine ⟨?_,fun y hy => radialFactor_error hm (hR _ hy),?_⟩
  · intro y hy
    obtain ⟨n,hn,he⟩ := normal_on_obstacle hs (envelope_le hk)
      (hk.isClosed.frontier_subset hy) (envelope_on_frontier hk hc hy)
      (hm.trans_le (hR _ hy)) hδ
    rw [hN _ _ hn]
    exact he
  · intro y hy z hz
    rw [mul_assoc]
    exact (radialFactor_lip hm (hR _ hy) (hR _ hz)).trans
      (mul_le_mul_of_nonneg_left (radius_lip_on_obstacle hl
        (hk.isClosed.frontier_subset hy) (hk.isClosed.frontier_subset hz)
        (envelope_on_frontier hk hc hy) (envelope_on_frontier hk hc hz)) (by positivity))

end Crossing.Contact
end
