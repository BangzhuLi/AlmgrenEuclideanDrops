module

public import Frontier.SharpCoefficient
public import Frontier.FlatMinimizers
public import Frontier.GeneralDrops

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {K E : Set (Model.X n)} {m v : ℝ}

/-- Subtract the quadratic centered at a specified point. There is no
coercivity condition on the resulting function. -/
def modulusResidual (g : Model.X n → ℝ) (m : ℝ) (b x : Model.X n) : ℝ :=
  g x - m/2 * ‖x-b‖^2

theorem modulusResidual_convex_zero {b : Model.X n}
    (hc : ConvexOn ℝ univ (modulusResidual g m b)) :
    ConvexOn ℝ univ (g - sharpQuadratic m) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy s t hs ht hst
  have h := hc.2 hx hy hs ht hst
  simp only [Pi.sub_apply, modulusResidual, sharpQuadratic, smul_eq_mul, norm_sub_sq_real,
    inner_add_left, real_inner_smul_left] at h ⊢
  linear_combination h - (m / 2 * ‖b‖ ^ 2) * hst

theorem modulus_support {b x : Model.X n}
    (hc : ConvexOn ℝ univ (modulusResidual g m b))
    (hd : DifferentiableAt ℝ g x) (y : Model.X n) :
    m/2 * ‖y-x‖^2 ≤ bregmanCost g (x,y) := by
  have hq : DifferentiableAt ℝ (sharpQuadratic m) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m/2) |>.differentiableAt
  have h := OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient
    (modulusResidual_convex_zero hc) (hd.sub hq).hasFDerivAt y (mem_univ _)
  change (g - (sharpQuadratic m : Model.X n → ℝ)) x +
    inner ℝ (gradient (g - sharpQuadratic m) x) (y-x) ≤ (g - (sharpQuadratic m : Model.X n → ℝ)) y at h
  change m/2 * ‖(x,y).2 - (x,y).1‖^2 ≤ _
  rw [← sharpQuadratic_cost m (x,y)]
  unfold bregmanCost Model.linearCost
  simp only [Pi.sub_apply, inner_gradient_left, fderiv_sub hd hq,
    sub_apply] at h ⊢
  linarith only [h]

/-- The infimum comparison does not require attainment, finite second
moments, differentiability everywhere, or positive modulus. -/
theorem squareCost_le_bregman_of_modulus {b : Model.X n}
    (hg : ConvexOn ℝ univ g) (hm : 0 ≤ m)
    (hc : ConvexOn ℝ univ (modulusResidual g m b)) (K E : Set (Model.X n)) :
    ENNReal.ofReal (m/2) * Model.squareCost K E ≤ Model.bregman g K E := by
  unfold Model.bregman
  refine le_iInf fun π => le_iInf fun hπ => ?_
  let q := fun z : Model.X n × Model.X n => ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)
  have hs : Model.squareCost K E ≤ ∫⁻ z, q z ∂π := iInf₂_le π hπ
  apply le_trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ ENNReal.ofReal (m/2) from bot_le))
  rw [← lintegral_const_mul' _ q ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [coupling_differentiable_ae hg hπ] with z hz
  unfold q
  rw [← ENNReal.ofReal_mul (div_nonneg hm (by norm_num))]
  exact ENNReal.ofReal_le_ofReal (modulus_support hc hz z.2)

end Crossing.Contact
end
