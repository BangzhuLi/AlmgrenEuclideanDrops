module

public import Frontier.LiftedInverse
public import Frontier.SignedSupport
public import Frontier.RollingBall

@[expose] public section

/-! A test ball at a nearest support direction and a depth estimate.
Neither argument selects a differentiable nearest point map. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem signed_depth_ball (hn : 1 ≤ n) (hk : Model.body K)
    (hy : ‖y-x‖ ≤ -signedSupport K x) : y ∈ K := by
  apply (signedSupport_nonpos_iff hn hk).mp
  have h := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) y x
  rw [Real.norm_eq_abs, NNReal.coe_one, one_mul] at h
  linarith only [(abs_le.mp h).2,hy]

theorem signed_foot_test (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hi : InnerSpheres K r) (hx : x ∈ K) (he : SignedMax K x e) (hz : ‖z‖ ≤ 1) :
    x + (r/2) • (z-e) ∈ K := by
  have hd := (signedSupport_nonpos_iff hn hk).mpr hx
  have hh : 0 ≤ r/2 := by positivity
  by_cases hs : -signedSupport K x ≤ r
  · apply hi _ _ (signedMax_outer hk he)
    rw [mem_closedBall,dist_eq_norm]
    have h : x + (r/2) • (z-e) - (x - signedSupport K x • e - r • e) =
        (r/2) • z + (signedSupport K x + r/2) • e := by module
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hh,Real.norm_eq_abs,he.1,mul_one]
    have h' : |signedSupport K x + r/2| ≤ r/2 := abs_le.mpr
      ⟨by linarith only [hs],by linarith only [hd]⟩
    linarith only [mul_le_mul_of_nonneg_left hz hh,h']
  · apply signed_depth_ball hn hk
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh]
    have h : ‖z-e‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [he.1]
      linarith only [hz]
    linarith only [mul_le_mul_of_nonneg_left h hh,not_le.mp hs]

end Crossing.Contact
end
