module

public import Frontier.DistanceGradient
public import Frontier.SignedTrace

@[expose] public section

/-! Project to the boundary before differentiating a normal. On the
boundary the distance factor vanishes, so differentiability of the normal
is not needed in differentiating the projection itself. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

def normalFoot (K : Set (Model.X n)) (x : Model.X n) :=
  x - signedSupport K x • gradient (signedSupport K) x

theorem normalFoot_collar (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) (hx : -(r/2) < signedSupport K x) :
    normalFoot K x ∈ frontier K ∧
    gradient (signedSupport K) (normalFoot K x) = gradient (signedSupport K) x := by
  have ht := signedMax_outer hk ((signed_collar hn hk hr h).2.1 x hx)
  exact ⟨outer_on_frontier ht,signedSupport_gradient_outer hn hk hr h ht⟩

theorem normalFoot_frontier (hn : 1 ≤ n) (hk : Model.body K) (hx : x ∈ frontier K) :
    normalFoot K x = x := by
  rw [normalFoot,signedSupport_frontier hn hk hx,zero_smul,sub_zero]

theorem normalFoot_derivative (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) (hx : x ∈ frontier K) :
    HasFDerivAt (normalFoot K) (LinearMap.toContinuousLinearMap (P (gradient (signedSupport K) x))) x := by
  let d := signedSupport K
  let V := gradient d
  have hz : d x = 0 := signedSupport_frontier hn hk hx
  have hxb : -(r/2) < d x := by rw [hz]; linarith
  obtain ⟨_,hmax,hl⟩ := signed_collar hn hk hr h
  have hxc : ∀ᶠ y in 𝓝 x, -(r/2) < d y :=
    (isOpen_lt continuous_const (continuous_signedSupport hn hk)).eventually_mem hxb
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have he : ∀ᶠ y in 𝓝 x, (3/r)*‖y-x‖ < ε := by
    have hc : ContinuousAt (fun y => (3/r)*‖y-x‖) x := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hxc,he] with y hy he'
  have ha : |d y| ≤ ‖y-x‖ := by
    have ha := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) y x
    simpa only [d,signedSupport_frontier hn hk hx,sub_zero,Real.norm_eq_abs,NNReal.coe_one,one_mul] using ha
  have hb : |inner ℝ (V x) (y-x) - d y| ≤ ‖y-x‖^2/(2*r) := by
    have h₁ := signedSupport_lower hk (hmax x hxb) y
    have h₂ := signedMax_quadratic hn hk hr h (hmax x hxb)
      (show -r < d x by linarith) y
    rw [signedSupport_frontier hn hk hx,sub_zero] at h₁ h₂
    rw [add_zero] at h₂
    exact (abs_of_nonpos (sub_nonpos.mpr h₁)).trans_le (by rw [neg_sub]; exact h₂)
  rw [normalFoot_frontier hn hk hx]
  change ‖y - d y • V y - x - P (V x) (y-x)‖ ≤ ε * ‖y-x‖
  have eq : y - d y • V y - x - P (V x) (y-x) =
      (inner ℝ (V x) (y-x) - d y) • V x + d y • (V x - V y) := by
    rw [P_apply,sub_smul,smul_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have hv : ‖V x‖ = 1 := (hmax x hxb).1
  rw [norm_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,norm_sub_rev (V x)]
  refine (add_le_add hb (mul_le_mul ha (hl y hy x hxb) (norm_nonneg _) (norm_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he'.le (norm_nonneg _))
  field_simp
  nlinarith [sq_nonneg ‖y-x‖]

end Crossing.Contact
end
