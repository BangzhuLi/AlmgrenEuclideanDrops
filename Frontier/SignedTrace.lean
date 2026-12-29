module

public import Frontier.SignedCollar

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {x u : Model.X n} {r : ℝ}

/-- Absolute signed support is attained as the distance to the frontier.
No regularity of the convex body is required. -/
theorem signedSupport_nearest (hn : 1 ≤ n) (hk : Model.body K) (x : Model.X n) :
    ∃ p ∈ frontier K, ‖x-p‖ = |signedSupport K x| ∧
      ∀ q ∈ frontier K, |signedSupport K x| ≤ ‖x-q‖ := by
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  refine ⟨_,outer_on_frontier (signedMax_outer hk hu),?_,?_⟩
  · rw [sub_sub_cancel,norm_smul,hu.1,mul_one,Real.norm_eq_abs]
  · intro q hq
    have h := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) x q
    rwa [signedSupport_frontier hn hk hq,sub_zero,Real.norm_eq_abs,NNReal.coe_one,one_mul] at h

/-- A supporting direction remains maximizing along its normal ray,
including the inward segment up to the center of the rolling ball. -/
theorem signedSupport_normal_ray (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hx : Outer K x u) {t : ℝ} (ht : -r ≤ t) :
    signedSupport K (x + t • u) = t ∧ SignedMax K (x + t • u) u := by
  have he : inner ℝ u (x + t • u) - bodySupport K u = t := by
    rw [bodySupport_outer hk hx,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hx.2.1]
    ring
  have hh : t ≤ signedSupport K (x + t • u) := he.ge.trans (le_signedSupport hk hx.2.1 (x + t • u))
  obtain ⟨v,hv⟩ := signedSupport_max hn hk (x + t • u)
  have hw := bodySupport_width hk hr (hs _ _ hx) v
  rw [inner_sub_right,real_inner_smul_right,hv.1] at hw
  have h := real_inner_le_norm v u
  rw [hv.1,hx.2.1,mul_one] at h
  have ho : signedSupport K (x + t • u) ≤ t := by
    rw [hv.2,inner_add_right,real_inner_smul_right]
    linarith only [hw,mul_le_mul_of_nonneg_left h (show 0 ≤ r+t by linarith only [ht])]
  have hz := le_antisymm ho hh
  exact ⟨hz,hx.2.1,hz.trans he.symm⟩

/-- Ambient extension of the symmetric distance test used on exposed
faces. There is no central subtraction: it is evaluated on the zero set. -/
def signedTrace (K : Set (Model.X n)) (s : ℝ) (x : Model.X n) : ℝ :=
  (s^2)⁻¹ * ∑ i : Fin n, (signedSupport K (x + s • EuclideanSpace.single i (1 : ℝ)) +
    signedSupport K (x - s • EuclideanSpace.single i (1 : ℝ)))

theorem signedTrace_convex (hn : 1 ≤ n) (hk : Model.body K) (s : ℝ) :
    ConvexOn ℝ univ (signedTrace K s) := by
  have h := signedSupport_convex hn hk
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [signedTrace,smul_eq_mul]
  rw [mul_left_comm a,mul_left_comm b,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let v : Model.X n := s • EuclideanSpace.single i (1 : ℝ)
  have hp := h.2 (mem_univ (x+v)) (mem_univ (y+v)) ha hb hab
  have hm := h.2 (mem_univ (x-v)) (mem_univ (y-v)) ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at hp
  rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul] at hm
  simp only [smul_eq_mul] at hp hm
  unfold v at hp hm
  linarith only [hp,hm]

theorem continuous_signedTrace (hn : 1 ≤ n) (hk : Model.body K) (s : ℝ) :
    Continuous (signedTrace K s) :=
  continuousOn_univ.mp ((signedTrace_convex hn hk s).continuousOn isOpen_univ)

/-- Each symmetric increment at a boundary point is nonnegative and
bounded by the squared step divided by the rolling radius. -/
theorem signedSupport_two_sided (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hx : x ∈ frontier K) (v : Model.X n) :
    signedSupport K (x+v) + signedSupport K (x-v) ∈ Icc 0 (‖v‖^2 / r) := by
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  have hz := signedSupport_frontier hn hk hx
  have ht : -r < signedSupport K x := by rw [hz]; exact neg_lt_zero.mpr hr
  have hp := signedMax_quadratic hn hk hr hs hu ht (x+v)
  have hm := signedMax_quadratic hn hk hr hs hu ht (x-v)
  have lp := signedSupport_lower hk hu (x+v)
  have lm := signedSupport_lower hk hu (x-v)
  rw [hz,sub_zero,add_sub_cancel_left] at hp lp
  rw [hz,sub_zero,show x-v-x = -v by module,inner_neg_right] at hm lm
  rw [norm_neg,add_zero] at hm
  rw [add_zero] at hp
  have he : ‖v‖^2 / r = ‖v‖^2 / (2*r) + ‖v‖^2 / (2*r) := by field_simp; ring
  refine ⟨by linarith only [lp,lm],?_⟩
  rw [he]
  linarith only [hp,hm]

/-- The trace bound is uniform in the step and the boundary point.
It includes the zero step by the convention for inversion in ℝ. -/
theorem signedTrace_bound (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hx : x ∈ frontier K) (s : ℝ) :
    signedTrace K s x ∈ Icc 0 ((n:ℝ)/r) := by
  let f (i : Fin n) := signedSupport K (x + s • EuclideanSpace.single i (1 : ℝ)) +
    signedSupport K (x - s • EuclideanSpace.single i (1 : ℝ))
  have h (i : Fin n) : f i ∈ Icc 0 (s^2 / r) := by
    have hz : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      change ‖(PiLp.single 2 i (1 : ℝ) : Model.X n)‖ = 1
      rw [PiLp.norm_single,norm_one]
    have ht := signedSupport_two_sided hn hk hr hs hx (s • EuclideanSpace.single i (1 : ℝ))
    rw [norm_smul,hz,mul_one,Real.norm_eq_abs,sq_abs] at ht
    exact ht
  change (s^2)⁻¹ * (∑ i, f i) ∈ Icc 0 ((n:ℝ)/r)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (h i).1),?_⟩
  have hb := Finset.sum_le_card_nsmul Finset.univ f (s^2/r) (fun i _ => (h i).2)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  by_cases h0 : s = 0
  · rw [h0,zero_pow (by decide : 2 ≠ 0),inv_zero,zero_mul]
    positivity
  rw [inv_mul_le_iff₀ (sq_pos_of_ne_zero h0)]
  exact hb.trans_eq (by ring)

end Crossing.Contact
end
