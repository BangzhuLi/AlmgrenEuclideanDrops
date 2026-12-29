module

public import Frontier.FrozenAffine

@[expose] public section

/-! Subtract an affine field before smoothing. The mean preserves its
linear part exactly. A smaller Lipschitz bound on the residual can
therefore improve the scale of the original affine approximation. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V U : X → X} {L : ℝ≥0} {b : X → ℝ} {t a : ℝ}
  {R A : X →L[ℝ] X} {D : Set X} {B C : ℝ} {x y : X}

theorem frozen_mean_add_linear (hb : RadialUnit μ b) (hu : Continuous U) (A : X →L[ℝ] X)
    (R : X →L[ℝ] X) (a : ℝ) (y : X) :
    frozenMean μ b R (fun z => U z + A z) a y = frozenMean μ b R U a y + A y := by
  have h₁ : Integrable (fun z => b z • U (y + a • R z)) μ :=
    (hb.smooth.continuous.smul (hu.comp (continuous_const.add
      (continuous_const.smul R.continuous)))).integrable_of_hasCompactSupport
        hb.compact.smul_right
  have h₂ : Integrable (fun z => b z • A y) μ :=
    (hb.smooth.continuous.integrable_of_hasCompactSupport hb.compact).smul_const _
  have h₃ : Integrable (fun z => b z • A (a • R z)) μ :=
    (hb.smooth.continuous.smul (A.continuous.comp
      (continuous_const.smul R.continuous))).integrable_of_hasCompactSupport
        hb.compact.smul_right
  have h₀ : (∫ z, b z • A (a • R z) ∂μ) = 0 := by
    have h := integral_neg_eq_self (fun z : X => b z • A (a • R z)) μ
    simp only [hb.even,map_neg,smul_neg,integral_neg] at h
    have he : (2:ℝ) • (∫ z, b z • A (a • R z) ∂μ) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h.symm
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  simp only [frozenMean,map_add,smul_add]
  have h₂₃ : Integrable (fun z => b z • A y + b z • A (a • R z)) μ := h₂.add h₃
  rw [integral_add h₁ h₂₃,integral_add h₂ h₃,h₀,add_zero,
    integral_smul_const,hb.mass,one_smul]

theorem frozen_affine_residual
    (hV : LipschitzOnWith L (fun z => V z - A z) (closedBall x (2*a)))
    (hb : RadialUnit μ b) (hD : R.det ≠ 0) (hR : ‖R‖ ≤ 1)
    (hc : ∀ z, ‖z‖ ≤ 2 * ‖R z‖) (hB : 0 ≤ B)
    (hmean : ∀ y t, 0 < t → closedBall y t ⊆ D →
      ‖frozenMean μ b R V t y - V y‖ ≤ B * (‖y-x‖ + t) * t)
    (ha : 0 < a) (ht' : t ≤ 1) (hi : closedBall x (2*a) ⊆ D)
    (hL : (L:ℝ)*t^2 ≤ C*a) :
    ∃ P : X →L[ℝ] X, ∀ w, ‖w‖ ≤ a*t →
      ‖V (x+w) - V x - P w‖ ≤
        (3*B + 4 * radialKernelCost μ b * (lipschitzExtensionConstant X:ℝ)*C)*a^2 := by
  obtain ⟨U,hU,he⟩ := hV.extend_finite_dimension
  let W := fun z => U z + A z
  have he' : EqOn V W (closedBall x (2*a)) := by
    intro z hz
    unfold W
    rw [← he hz,sub_add_cancel]
  obtain ⟨P,hP⟩ := frozen_taylor hU hb hD hR hc x ha
  let G := frozenMean μ b R W a
  have hG (y : X) (hy : ‖y-x‖ ≤ a) : ‖G y - V y‖ ≤ B * (‖y-x‖ + a) * a := by
    have hy' : closedBall y a ⊆ closedBall x (2*a) := by
      intro z hz
      rw [mem_closedBall]
      rw [← dist_eq_norm] at hy
      rw [mem_closedBall] at hz
      exact (dist_triangle z y x).trans (by linarith only [hy,hz])
    have hs := (closedBall_subset_closedBall (mul_le_of_le_one_left ha.le hR)).trans hy'
    unfold G
    rw [← frozen_mean_congr hb ha hs he']
    exact hmean _ _ ha (hy'.trans hi)
  have h₀ : ‖G x - V x‖ ≤ B * a^2 := by
    refine (hG x (by simpa using ha.le)).trans ?_
    rw [sub_self,norm_zero]
    exact le_of_eq (by ring)
  refine ⟨P+A,fun w hw => ?_⟩
  have hw' : ‖x+w-x‖ ≤ a := by
    rw [add_sub_cancel_left]
    exact hw.trans (mul_le_of_le_one_right ha.le ht')
  have h₁ : ‖V (x+w) - G (x+w)‖ ≤ 2 * B * a^2 := by
    rw [norm_sub_rev]
    refine (hG _ hw').trans ?_
    calc
      _ ≤ B * (a+a) * a := by gcongr
      _ = _ := by ring
  let E : ℝ := lipschitzExtensionConstant X
  have hE : 0 ≤ E := NNReal.coe_nonneg _
  have h₂ : ‖G (x+w) - G x - (P+A) w‖ ≤ 4 * radialKernelCost μ b * E*C*a^2 := by
    have hdiv : 2 * ‖w‖ / a ≤ 2*t := by
      rw [div_le_iff₀ ha]
      linarith only [hw]
    have hcost := radialKernelCost_nonneg μ b
    have heq : G (x+w) - G x - (P+A) w =
        frozenMean μ b R U a (x+w) - frozenMean μ b R U a x - P w := by
      unfold G W
      rw [frozen_mean_add_linear hb hU.continuous,frozen_mean_add_linear hb hU.continuous,
        map_add]
      change _ - _ - (P w + A w) = _
      abel
    rw [heq]
    have h := hP w
    rw [NNReal.coe_mul] at h
    refine h.trans ?_
    calc
      _ ≤ radialKernelCost μ b * (E*(L:ℝ)*a) * (2*t)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2)
          (mul_nonneg hcost (by positivity))
      _ = (4*radialKernelCost μ b*E*a)*((L:ℝ)*t^2) := by ring
      _ ≤ (4*radialKernelCost μ b*E*a)*(C*a) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  rw [show V (x+w) - V x - (P+A) w =
    (V (x+w) - G (x+w)) + (G x - V x) + (G (x+w) - G x - (P+A) w) by abel]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₀)) h₂ |>.trans ?_)
  unfold E
  exact le_of_eq (by ring)

end Crossing.Contact
end
