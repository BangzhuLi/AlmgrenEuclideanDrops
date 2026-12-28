import Frontier.ScaledHalfTest

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

def localKernel (k : Model.X n → ℝ) (x : Model.X n) (r : ℝ) (y : Model.X n) :=
  k (r⁻¹ • (y-x)) / r^n

theorem localKernel_rescale (hr : 0 < r) (f : Model.X n → ℝ) (x : Model.X n) :
    (∫ y, f y * localKernel k x r y) = ∫ z, f (x+r • z) * k z := by
  let g := fun y => f (x+y) * k (r⁻¹ • y)
  have hdim : Module.finrank ℝ (Model.X n) = n := finrank_euclideanSpace_fin
  calc
    _ = ∫ y, f (x+y) * localKernel k x r (x+y) :=
      (integral_add_left_eq_self _ x).symm
    _ = (∫ y, g y) / r^n := by
      simp only [localKernel,add_sub_cancel_left,← mul_div_assoc,g,integral_div]
    _ = ∫ z, g (r • z) := by
      rw [Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le),
        hdim,smul_eq_mul,div_eq_mul_inv,mul_comm]
    _ = _ := by simp only [g,inv_smul_smul₀ hr.ne']

theorem localKernel_integral (hr : 0 < r) (x : Model.X n) :
    (∫ y, localKernel k x r y) = ∫ z, k z := by
  simpa using localKernel_rescale (k := k) hr (fun _ => 1) x

theorem localKernel_support (hr : 0 < r) (hs : Function.support k ⊆ ball 0 1)
    (x : Model.X n) : Function.support (localKernel k x r) ⊆ ball x r := by
  intro y hy
  have ha : r⁻¹ • (y-x) ∈ Function.support k := by
    intro h
    exact hy (by simp [localKernel,h])
  have h := hs ha
  rw [mem_ball,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_lt_iff₀ hr,mul_one] at h
  rwa [mem_ball,dist_eq_norm]

theorem localKernel_integrable (hr : 0 < r) (hk : Continuous k)
    (hs : Function.support k ⊆ ball 0 1) (x : Model.X n) :
    Integrable (localKernel k x r) volume := by
  have hc : Continuous (localKernel k x r) := by unfold localKernel; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x r) ((localKernel_support hr hs x).trans ball_subset_closedBall))

theorem localKernel_bound (hr : 0 < r) (hb : ∀ z, ‖k z‖ ≤ L) (x y : Model.X n) :
    ‖localKernel k x r y‖ ≤ L/r^n := by
  rw [localKernel,norm_div,Real.norm_of_nonneg (show 0 ≤ r^n by positivity)]
  exact div_le_div_of_nonneg_right (hb _) (by positivity)

end Crossing.Contact
end
