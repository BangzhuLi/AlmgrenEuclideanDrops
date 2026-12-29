module

public import Frontier.EulerCharts

@[expose] public section

/-! Normal transport in an inner rolling collar.
The translation parameter is constant when taking the ambient derivative. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {r t : ℝ} {x : Model.X n}

/-- A shift along the normal preserves it as long as both levels stay in
the open collar. There is no restriction on the sign of the shift. -/
theorem signed_normal_shift (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hx : -(r/2) < signedSupport K x)
    (ht : -(r/2) < signedSupport K x - t) :
    let N := gradient (signedSupport K)
    signedSupport K (x - t • N x) = signedSupport K x - t ∧
      N (x - t • N x) = N x := by
  intro N
  have ho : Outer K (normalFoot K x) (N x) :=
    signedMax_outer hk ((signed_collar hn hk hr hs).2.1 x hx)
  have hy := signedSupport_normal_ray hn hk hr hs ho
    (show -r ≤ signedSupport K x - t by linarith only [hr,ht])
  have he : normalFoot K x + (signedSupport K x - t) • N x = x - t • N x := by
    change x - signedSupport K x • N x + (signedSupport K x - t) • N x = _
    rw [sub_smul]
    abel
  rw [he] at hy
  exact ⟨hy.1, signedMax_gradient hn hk hr hs (x := x - t • N x)
    (by rw [hy.1]; exact ht) hy.2⟩

/-- The ambient identity holds on a neighbourhood with the same fixed t. -/
theorem signed_normal_shift_eventually (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hx : -(r/2) < signedSupport K x)
    (ht : -(r/2) < signedSupport K x - t) :
    let N := gradient (signedSupport K)
    N =ᶠ[𝓝 x] fun y => N (y - t • N y) := by
  intro N
  have h₁ : ∀ᶠ y in 𝓝 x, -(r/2) < signedSupport K y :=
    (isOpen_lt continuous_const (continuous_signedSupport hn hk)).eventually_mem hx
  have h₂ : ∀ᶠ y in 𝓝 x, -(r/2) < signedSupport K y - t :=
    (isOpen_lt continuous_const ((continuous_signedSupport hn hk).sub
      continuous_const)).eventually_mem ht
  filter_upwards [h₁,h₂] with y hy hyt
  exact (signed_normal_shift hn hk hr hs hy hyt).2.symm

/-- At an ambient differentiability point whose foot is also good, transport
the derivative from the boundary without inverting the normal coordinates. -/
theorem signed_normal_shift_deriv (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hx : -(r/2) < signedSupport K x)
    (hd : DifferentiableAt ℝ (gradient (signedSupport K)) x)
    (hp : DifferentiableAt ℝ (gradient (signedSupport K)) (normalFoot K x)) :
    let J := fderiv ℝ (gradient (signedSupport K))
    (J (normalFoot K x)).comp
      (ContinuousLinearMap.id ℝ (Model.X n) - signedSupport K x • J x) = J x := by
  let N := gradient (signedSupport K)
  let a := signedSupport K x
  let F := fun y => y - a • N y
  have hF : HasFDerivAt F
      (ContinuousLinearMap.id ℝ (Model.X n) - a • fderiv ℝ N x) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub (hd.hasFDerivAt.const_smul a)
  have hp' : DifferentiableAt ℝ N (F x) := hp
  have he : N =ᶠ[𝓝 x] N ∘ F := signed_normal_shift_eventually hn hk hr hs hx
    (t := a) (by unfold a; rw [sub_self]; exact neg_lt_zero.mpr (half_pos hr))
  exact ((hp'.hasFDerivAt.comp x hF).congr_of_eventuallyEq he).unique hd.hasFDerivAt

/-- Operator bound on the open collar. The derivative is interpreted at
actual differentiability points in the transport estimates below. -/
theorem signed_normal_fderiv_le (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hx : -(r/2) < signedSupport K x) :
    ‖fderiv ℝ (gradient (signedSupport K)) x‖ ≤ 2/r := by
  let U := {y | -(r/2) < signedSupport K y}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_signedSupport hn hk)
  have hl : LipschitzOnWith (Real.toNNReal (2/r)) (gradient (signedSupport K)) U := by
    rw [lipschitzOnWith_iff_norm_sub_le,Real.coe_toNNReal _ (by positivity)]
    exact (signed_collar hn hk hr hs).2.2
  have h := norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds (show x ∈ U from hx)) hl
  rwa [Real.coe_toNNReal _ (by positivity)] at h

/-- The two normal derivatives differ in operator norm by at most the
distance to the surface times the square of the collar Lipschitz bound. -/
theorem signed_normal_shift_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hx : -(r/2) < signedSupport K x)
    (hd : DifferentiableAt ℝ (gradient (signedSupport K)) x)
    (hp : DifferentiableAt ℝ (gradient (signedSupport K)) (normalFoot K x)) :
    let J := fderiv ℝ (gradient (signedSupport K))
    ‖J x - J (normalFoot K x)‖ ≤ (2/r)^2 * |signedSupport K x| := by
  intro J
  let p := normalFoot K x
  have hz : signedSupport K p = 0 :=
    signedSupport_frontier hn hk (normalFoot_collar hn hk hr hs hx).1
  have h₁ : ‖J x‖ ≤ 2/r := signed_normal_fderiv_le hn hk hr hs hx
  have h₂ : ‖J p‖ ≤ 2/r := signed_normal_fderiv_le hn hk hr hs
    (x := p) (by rw [hz]; exact neg_lt_zero.mpr (half_pos hr))
  have he := signed_normal_shift_deriv hn hk hr hs hx hd hp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hv : J p (v - signedSupport K x • J x v) = J x v :=
    DFunLike.congr_fun he v
  rw [map_sub,map_smul] at hv
  have heq : (J x - J p) v = -(signedSupport K x • J p (J x v)) := by
    change J x v - J p v = _
    exact (congrArg (fun w => w - J p v) hv.symm).trans (by abel)
  change ‖(J x - J p) v‖ ≤ _
  rw [heq,norm_neg,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |signedSupport K x| * ((2/r) * ‖J x v‖) :=
      mul_le_mul_of_nonneg_left ((J p).le_of_opNorm_le h₂ _) (abs_nonneg _)
    _ ≤ |signedSupport K x| * ((2/r) * ((2/r) * ‖v‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((J x).le_of_opNorm_le h₁ _) (by positivity)) (abs_nonneg _)
    _ = _ := by ring

/-- Trace estimate in the same coordinates as the model divergence. -/
theorem divField_sub_le_fderiv (Z : Model.X n → Model.X n) (x y : Model.X n) :
    |Model.divField Z x - Model.divField Z y| ≤
      (n : ℝ) * ‖fderiv ℝ Z x - fderiv ℝ Z y‖ := by
  let T := fderiv ℝ Z x - fderiv ℝ Z y
  let e := fun i : Fin n => (EuclideanSpace.single i (1 : ℝ) : Model.X n)
  have hn (i : Fin n) : ‖e i‖ = 1 := by
    change ‖(PiLp.single 2 i (1 : ℝ) : Model.X n)‖ = 1
    rw [PiLp.norm_single,norm_one]
  have hc (i : Fin n) : ‖(T (e i)) i‖ ≤ ‖T‖ := by
    have h := abs_real_inner_le_norm (T (e i)) (e i)
    rw [hn i,mul_one] at h
    refine le_trans ?_ ((T.le_opNorm (e i)).trans_eq (by rw [hn i,mul_one]))
    simpa [Real.norm_eq_abs,e,EuclideanSpace.inner_single_right] using h
  rw [Model.divField,Model.divField,← Finset.sum_sub_distrib,← Real.norm_eq_abs]
  change ‖∑ i : Fin n, (T (e i)) i‖ ≤ (n : ℝ) * ‖T‖
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ‖T‖ := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Mean curvature trace transported back to the boundary foot. -/
theorem signedMean_normalFoot_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hx : -(r/2) < signedSupport K x)
    (hd : DifferentiableAt ℝ (gradient (signedSupport K)) x)
    (hp : DifferentiableAt ℝ (gradient (signedSupport K)) (normalFoot K x)) :
    |signedMean K x - signedMean K (normalFoot K x)| ≤
      (n : ℝ) * (2/r)^2 * |signedSupport K x| := by
  refine (divField_sub_le_fderiv (gradient (signedSupport K)) x (normalFoot K x)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (signed_normal_shift_bound hn hk hr hs hx hd hp) (by positivity)

/-- The final pointwise estimate only needs a bound on the potential
between x and its own foot. No volume-a.e. statement is presumed. -/
theorem signed_euler_error_of_foot (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hx : -(r/2) < signedSupport K x)
    (hd : DifferentiableAt ℝ (gradient (signedSupport K)) x)
    (hp : DifferentiableAt ℝ (gradient (signedSupport K)) (normalFoot K x))
    {g : Model.X n → ℝ} {a L : ℝ}
    (he : signedMean K (normalFoot K x) + g (normalFoot K x) = a)
    (hg : |g x - g (normalFoot K x)| ≤ L * ‖x - normalFoot K x‖) :
    |signedMean K x + g x - a| ≤
      ((n : ℝ) * (2/r)^2 + L) * |signedSupport K x| := by
  have heq : ‖x - normalFoot K x‖ = |signedSupport K x| := by
    have hu : ‖gradient (signedSupport K) x‖ = 1 := ((signed_collar hn hk hr hs).2.1 x hx).1
    rw [normalFoot,sub_sub_cancel,norm_smul,hu,mul_one,Real.norm_eq_abs]
  rw [heq] at hg
  rw [← he,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (signedMean_normalFoot_bound hn hk hr hs hx hd hp) hg)

end Crossing.Contact
end
