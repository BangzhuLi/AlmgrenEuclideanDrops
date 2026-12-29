module

public import Frontier.LevelTilt
public import Frontier.NormalizeTrace
public import Frontier.UnitMoll
public import Frontier.SmoothGradient

@[expose] public section

/-! Coercive Hessian and curvature of a quadratically tilted approximation. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {f : Model.X n → ℝ} {h : ℝ}

/-- Quantitative strict convexity, with no assumption of strict convexity of f. -/
theorem levelTilt_hessian (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ univ f)
    (h : ℝ) (x w : Model.X n) :
    h * ‖w‖^2 ≤ inner ℝ (fderiv ℝ (gradient (levelTilt f h)) x w) w := by
  have hd := (smooth_gradient_C1 hf).differentiable one_ne_zero x
  rw [levelTilt_gradient (hf.differentiable (by decide)),(tilt_field_deriv hd h).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (by rw [real_inner_comm];exact (smooth_gradient_psd hf hc x).2 w)

/-- The small extra tilt gives a uniform lower bound for the gradient and an
explicit bound for the normalized divergence. No continuity modulus of the
unmollified Hessian is needed. -/
theorem tilt_curvature_error {Y : Model.X n → Model.X n} {B D R ε : ℝ}
    (hd : DifferentiableAt ℝ Y x) (hu : ‖u‖ = 1) (hh : 0 < h)
    (hD : 0 ≤ D) (hx : ‖x‖ ≤ R) (ha : |a| ≤ R)
    (hy : ‖Y x - u‖ ≤ B*h) (hb : (B + R)*h ≤ 1/2)
    (ht : |Model.divField Y x - a| ≤ ε)
    (hp : ∀ z, ‖z‖ = 1 →
      |inner ℝ z (fderiv ℝ Y x z)| ≤ (‖z-u‖ + B*h)*D) :
    let W := fun y => Y y + h • y
    1/2 ≤ ‖W x‖ ∧
    |Model.divField (fun y => ‖W y‖⁻¹ • W y) x - a| ≤
      2 * (ε + ((n : ℝ) + (2*(B + R) + B)*D + 1 + (B + R)*R)*h) := by
  intro W
  let z := ‖W x‖⁻¹ • W x
  have hw : ‖W x - u‖ ≤ (B + R)*h := by
    change ‖Y x + h • x - u‖ ≤ _
    rw [add_sub_right_comm,add_mul,mul_comm R h]
    refine (norm_add_le _ _).trans (add_le_add hy ?_)
    rw [norm_smul_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left hx hh.le
  have he : |1 - ‖W x‖| ≤ (B + R)*h := by
    have he := abs_norm_sub_norm_le u (W x)
    rw [hu,norm_sub_rev] at he
    exact he.trans hw
  have hl : (1:ℝ)/2 ≤ ‖W x‖ := by linarith only [hb,(abs_le.mp he).2]
  obtain ⟨hz,hz'⟩ : ‖z‖ = 1 ∧ ‖z - u‖ ≤ 2*((B + R)*h) :=
    unit_retraction_error (H := fun w => ‖w‖⁻¹ • w) (fun _ _ => rfl) hu hw hb
  have htr : |Model.divField W x - a| ≤ ε + n*h := by
    unfold W
    rw [tilt_field_div hd,add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add ht (le_of_eq (abs_of_nonneg (by positivity))))
  have hpr : |inner ℝ z (fderiv ℝ W x z)| ≤ (2*((B+R)*h) + B*h)*D + h := by
    unfold W
    rw [tilt_field_radial hd h hz]
    refine (abs_add_le _ _).trans (add_le_add ((hp z hz).trans ?_) (abs_of_pos hh).le)
    exact mul_le_mul_of_nonneg_right (add_le_add_left hz' _) hD
  refine ⟨hl,(normalized_div_field_error (tilt_field_deriv hd h).differentiableAt
    (by norm_num) hl htr hpr he).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left ha ((abs_nonneg _).trans he)]

end Crossing.Contact
end
