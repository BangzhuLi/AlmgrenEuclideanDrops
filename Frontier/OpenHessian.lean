import Frontier.Alexandrov
import OAI.Analysis.BiholderTransport.Convexity.AlexandrovDerivative

/-! Local versions of Frontier.Local and Frontier.Positive.
The gradient is differentiated relative to *all* differentiability points,
including when the function only has convexity on an open domain. -/
open Set Filter MeasureTheory OAI.WeakMTWTransport
open scoped Topology
noncomputable section
namespace Crossing.Alex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {f : X → ℝ} {x p : X} {A : X →L[ℝ] X}

theorem gradient_relative_on {s : Set X} (hc : ConvexOn ℝ s f) (hx : x ∈ interior s)
    (hA : ∀ h k, inner ℝ (A h) k = inner ℝ h (A k))
    (hexp : HasQuadraticExpansion (fun h => f (x + h)) p A) :
    DifferentiableAt ℝ f x ∧ gradient f x = p ∧
      HasFDerivWithinAt (gradient f) A {z | DifferentiableAt ℝ f z} x := by
  have hfx : HasFDerivAt f (innerSL ℝ p) x := by
    have h := hexp.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
    simpa only [add_zero, zero_add] using h
  have hgrad : gradient f x = p := by
    rw [gradient, hfx.fderiv]
    exact (InnerProductSpace.toDual ℝ X).symm_apply_apply p
  refine ⟨hfx.differentiableAt, hgrad, ?_⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨R,hR,hRs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨δ, hδ, H⟩ := subgradient_uniform_differential hA hexp
    hR ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ),
    nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx)] with z hz hdist hzs
  have hs : IsSubgradientOn (fun h => f (x + h)) (Metric.ball 0 R)
      (z - x) (gradient f z) := by
    intro y hy
    have hxy : x + y ∈ s := hRs (by simpa [Metric.mem_ball,dist_eq_norm] using hy)
    have h := gradient_subgradient_on hc hzs
      (show DifferentiableAt ℝ f z from hz).hasFDerivAt (x + y) hxy
    dsimp only
    rw [show x + (z - x) = z by abel, show y - (z - x) = x + y - z by abel]
    exact h
  rw [hgrad]
  exact H (z - x) (gradient f z) (by simpa [Metric.mem_ball, dist_eq_norm] using hdist) hs


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A centered second difference eliminates the linear part. No continuity of the
derivative near the expansion point or symmetry of the operator is required. -/
theorem quadratic_nonneg_on {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    {s : Set E} (hc : ConvexOn ℝ s f) (hx : x ∈ interior s)
    (hexp : HasQuadraticExpansion (fun h => f (x + h)) p A) :
    ∀ v : E, 0 ≤ inner ℝ v (A v) := by
  obtain ⟨R,hR,hRs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hmid (h : E) (hh : ‖h‖ < R) : 2 * f x ≤ f (x + h) + f (x + -h) := by
    have he : (1/2 : ℝ) • (x + h) + (1/2 : ℝ) • (x + -h) = x := by
      rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, smul_add, ← add_smul]
      norm_num
    have hm := hc.2 (hRs (show x + h ∈ Metric.ball x R by simpa [Metric.mem_ball,dist_eq_norm] using hh))
      (hRs (show x + -h ∈ Metric.ball x R by simpa [Metric.mem_ball,dist_eq_norm] using hh))
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [he, smul_eq_mul, smul_eq_mul] at hm
    linarith only [hm]
  intro v
  by_contra ha
  have hneg : inner ℝ v (A v) < 0 := lt_of_not_ge ha
  let ε : ℝ := -inner ℝ v (A v) / (4 * (‖v‖ ^ 2 + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
  have hεeq : ε * (4 * (‖v‖ ^ 2 + 1)) = -inner ℝ v (A v) :=
    div_mul_cancel₀ _ (by positivity)
  have hsmall : inner ℝ v (A v) + 2 * ε * ‖v‖ ^ 2 < 0 := by
    linarith only [hneg, hε, hεeq]
  obtain ⟨d, hd, hrem⟩ := hexp ε hε
  let t : ℝ := min R d / (‖v‖ + 1)
  have ht : 0 < t := div_pos (lt_min hR hd) (by positivity)
  have hteq : t * (‖v‖ + 1) = min R d := div_mul_cancel₀ _ (by positivity)
  have hn : ‖t • v‖ < min R d := by
    rw [norm_smul_of_nonneg ht.le]
    linarith only [ht, hteq]
  have hn' := hn.trans_le (min_le_right _ _)
  have hp := (abs_le.mp (hrem (t • v) hn')).2
  have hm := (abs_le.mp (hrem (-(t • v)) (by simpa only [norm_neg] using hn'))).2
  simp only [quadraticTaylor, add_zero, norm_neg, map_neg, inner_neg_left,
    inner_neg_right, neg_neg] at hp hm
  have hsum : 0 ≤ inner ℝ (A (t • v)) (t • v) + 2 * ε * ‖t • v‖ ^ 2 := by
    linarith only [hmid (t • v) (hn.trans_le (min_le_left _ _)), hp, hm]
  have hsym : inner ℝ (A v) v = inner ℝ v (A v) := real_inner_comm _ _
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, hsym,
    norm_smul_of_nonneg ht.le] at hsum
  have hbad := mul_neg_of_pos_of_neg (pow_pos ht 2) hsmall
  linarith only [hsum, hbad]


end Crossing.Alex
end
