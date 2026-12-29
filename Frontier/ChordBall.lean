module

public import Frontier.LevelApprox

@[expose] public section

/-! An outer ball gives a supporting lower bound for the signed distance,
also for points strictly inside the body. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


def QuadraticSupport (K : Set (Model.X n)) (c : ℝ) : Prop :=
  ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y)

theorem QuadraticSupport.outer_ball (hq : QuadraticSupport K c) (hc : 0 < c)
    (hp : Outer K p u) (hy : y ∈ K) :
    ‖y - (p - (1/(2*c)) • u)‖ ≤ 1/(2*c) := by
  have h := hq _ _ hp _ hy
  rw [inner_sub_right] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [show y - (p - (1/(2*c)) • u) = (y-p) + (1/(2*c)) • u by abel,norm_add_sq_real,norm_smul,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*c)),hp.2.1,
    real_inner_smul_right,real_inner_comm u (y-p),inner_sub_right]
  rw [mul_one]
  have he : ‖y-p‖^2 ≤ (inner ℝ u p - inner ℝ u y) / c :=
    (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact h)
  rw [show 2 * (1 / (2*c) * (inner ℝ u y - inner ℝ u p)) =
    -((inner ℝ u p - inner ℝ u y)/c) by field_simp; ring]
  linarith only [he]

theorem signed_ball_lower (hk : Model.body K) (hball : ∀ z ∈ K, ‖z-p‖ ≤ R) (hn : 1 ≤ n) (y : Model.X n) :
    ‖y-p‖ ≤ R + signedSupport K y := by
  by_cases he : y = p
  · obtain ⟨v,hv⟩ := signedSupport_max hn hk y
    obtain ⟨z,hz,hm,-⟩ := bodySupport_max hk v
    have h := real_inner_le_norm v (z-p)
    rw [inner_sub_right,hv.1,one_mul] at h
    rw [hv.2,hm,he,sub_self,norm_zero]
    linarith only [h,hball z hz]
  let v := ‖y-p‖⁻¹ • (y-p)
  have hh : 0 < ‖y-p‖ := norm_sub_pos_iff.mpr he
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖y-p‖⁻¹ • (y-p) from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hh.ne']
  have hd : inner ℝ v y - inner ℝ v p = ‖y-p‖ := by
    rw [← inner_sub_right,show v = ‖y-p‖⁻¹ • (y-p) from rfl,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨z,hz,hm,-⟩ := bodySupport_max hk v
  have hl := real_inner_le_norm v (z-p)
  rw [inner_sub_right,hv,one_mul] at hl
  linarith only [hd,hl,hball z hz,hm,le_signedSupport hk hv y]

end Crossing.Contact
end
