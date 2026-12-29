module

public import Frontier.RollingNormal

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {x y u v : Model.X n}

/-- The support formula for signed distance, positive outside. -/
def signedSupport (K : Set (Model.X n)) (x : Model.X n) : ℝ :=
  sSup ((fun u => inner ℝ u x - bodySupport K u) '' Metric.sphere (0 : Model.X n) 1)

/-- A maximizing unit direction. -/
def SignedMax (K : Set (Model.X n)) (x u : Model.X n) : Prop :=
  ‖u‖ = 1 ∧ signedSupport K x = inner ℝ u x - bodySupport K u

private theorem support_sphere_max (hk : Model.body K)
    (hne : (Metric.sphere (0 : Model.X n) 1).Nonempty) (x : Model.X n) :
    ∃ u ∈ Metric.sphere (0 : Model.X n) 1,
      signedSupport K x = inner ℝ u x - bodySupport K u ∧
      ∀ v ∈ Metric.sphere (0 : Model.X n) 1,
        inner ℝ v x - bodySupport K v ≤ inner ℝ u x - bodySupport K u := by
  have hc : Continuous (bodySupport K) :=
    continuousOn_univ.mp ((bodySupport_convex hk).continuousOn isOpen_univ)
  exact (isCompact_sphere (0 : Model.X n) 1).exists_sSup_image_eq_and_ge hne
    (f := fun u => inner ℝ u x - bodySupport K u) (by fun_prop)

theorem signedSupport_max (hn : 1 ≤ n) (hk : Model.body K) (x : Model.X n) :
    ∃ u, SignedMax K x u := by
  have hne : (Metric.sphere (0 : Model.X n) 1).Nonempty := by
    refine ⟨PiLp.single 2 (⟨0,hn⟩ : Fin n) (1 : ℝ),?_⟩
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]
  obtain ⟨u,hu,he,-⟩ := support_sphere_max hk hne x
  rw [Metric.mem_sphere,dist_zero_right] at hu
  exact ⟨u,hu,he⟩

theorem le_signedSupport (hk : Model.body K) (hu : ‖u‖ = 1) (x : Model.X n) :
    inner ℝ u x - bodySupport K u ≤ signedSupport K x := by
  have hm : u ∈ Metric.sphere 0 1 := by rwa [Metric.mem_sphere, dist_zero_right]
  obtain ⟨v,-,he,hmax⟩ := support_sphere_max hk ⟨u,hm⟩ x
  exact (hmax u hm).trans_eq he.symm

theorem signedSupport_lower (hk : Model.body K) (hx : SignedMax K x u) (y : Model.X n) :
    inner ℝ u (y-x) ≤ signedSupport K y - signedSupport K x := by
  rw [inner_sub_right,hx.2]
  linarith only [le_signedSupport hk hx.1 y]

theorem signedSupport_convex (hn : 1 ≤ n) (hk : Model.body K) :
    ConvexOn ℝ univ (signedSupport K) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨u,hu⟩ := signedSupport_max hn hk (a • x + b • y)
  rw [hu.2,inner_add_right, real_inner_smul_right,real_inner_smul_right]
  simp only [smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (le_signedSupport hk hu.1 x) ha,
    mul_le_mul_of_nonneg_left (le_signedSupport hk hu.1 y) hb,
    congrArg (· * bodySupport K u) hab]

theorem continuous_signedSupport (hn : 1 ≤ n) (hk : Model.body K) :
    Continuous (signedSupport K) :=
  continuousOn_univ.mp ((signedSupport_convex hn hk).continuousOn isOpen_univ)

theorem signedSupport_lipschitz (hn : 1 ≤ n) (hk : Model.body K) :
    LipschitzWith 1 (signedSupport K) := by
  have h (x y : Model.X n) : signedSupport K x - signedSupport K y ≤ ‖x-y‖ := by
    obtain ⟨u,hu⟩ := signedSupport_max hn hk x
    have hm := signedSupport_lower hk hu y
    rw [← neg_sub x y,inner_neg_right] at hm
    have hb := real_inner_le_norm u (x-y)
    rw [hu.1,one_mul] at hb
    linarith only [hm,hb]
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [Real.norm_eq_abs,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by have hh := h y x; rw [norm_sub_rev] at hh; linarith only [hh], h x y⟩

/-- Extend the bound at unit directions to arbitrary vectors. -/
theorem signedSupport_hom_bound (hk : Model.body K) (x v : Model.X n) :
    inner ℝ v x ≤ bodySupport K v + signedSupport K x * ‖v‖ := by
  by_cases hv : v = 0
  · obtain ⟨p,hp⟩ := hk.2.2.mono interior_subset
    simpa [hv] using le_bodySupport hk hp v
  have hp := norm_pos_iff.mpr hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have h := le_signedSupport hk hu x
  rw [real_inner_smul_left,bodySupport_hom hk _ (inv_pos.mpr hp),← mul_sub,
    inv_mul_le_iff₀ hp] at h
  linarith only [h]

theorem signedSupport_nonpos_iff (hn : 1 ≤ n) (hk : Model.body K) :
    signedSupport K x ≤ 0 ↔ x ∈ K := by
  constructor
  · intro hx
    apply mem_of_bodySupport hk
    intro v
    exact (signedSupport_hom_bound hk x v).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hx (norm_nonneg _)))
  · intro hx
    obtain ⟨u,hu⟩ := signedSupport_max hn hk x
    rw [hu.2]
    exact sub_nonpos.mpr (le_bodySupport hk hx u)

theorem signedSupport_frontier (hn : 1 ≤ n) (hk : Model.body K) (hx : x ∈ frontier K) :
    signedSupport K x = 0 := by
  obtain ⟨u,hu⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hx
  have h := le_signedSupport hk hu.2.1 x
  rw [bodySupport_outer hk hu,sub_self] at h
  exact le_antisymm ((signedSupport_nonpos_iff hn hk).mpr hu.1) h

/-- The maximizing direction supports K at the signed offset point.
For positive offsets we use the support of the outer parallel body. -/
theorem signedMax_outer (hk : Model.body K) (hx : SignedMax K x u) :
    Outer K (x - signedSupport K x • u) u := by
  have he : bodySupport K u = inner ℝ u (x - signedSupport K x • u) := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx.1]
    linarith only [hx.2]
  refine ⟨mem_of_bodySupport hk ?_,hx.1,?_⟩
  · intro v
    rcases le_or_gt (signedSupport K x) 0 with hd|hd
    · have h := real_inner_le_norm v u
      rw [hx.1,mul_one] at h
      rw [inner_sub_right,real_inner_smul_right]
      linarith only [signedSupport_hom_bound hk x v,mul_le_mul_of_nonpos_left h hd]
    · let f := fun w => bodySupport K w + signedSupport K x * ‖w‖
      have hcv : ConvexOn ℝ univ (fun w => f w - signedSupport K x * ‖w‖) := by
        simpa only [f,add_sub_cancel_right] using bodySupport_convex hk
      have hfu : f u = inner ℝ u x := by
        unfold f
        rw [hx.1,mul_one]
        linarith only [hx.2]
      have h := rolling_support_contact hd hcv x u hx.1 (signedSupport_hom_bound hk x) hfu v
      unfold f at h
      linarith only [h]
  · intro y hy
    rw [inner_sub_right,← he]
    exact sub_nonpos.mpr (le_bodySupport hk hy u)

theorem signedSupport_zero_iff (hn : 1 ≤ n) (hk : Model.body K) :
    signedSupport K x = 0 ↔ x ∈ frontier K := by
  refine ⟨fun hx => ?_, signedSupport_frontier hn hk⟩
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  simpa only [hx,zero_smul,sub_zero] using outer_on_frontier (signedMax_outer hk hu)

end Crossing.Contact
end
