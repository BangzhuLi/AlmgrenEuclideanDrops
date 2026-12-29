module

public import Frontier.SignedSupport

@[expose] public section

/-! A fixed outer parallel body for testing a clipped layer by Gauss' law. -/

open Set Metric Filter
open scoped Topology Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {ψ : Model.X n → ℝ}

/-- The unit parallel body supplies both rolling balls and a uniform
gap on its frontier. This requires no regularity of the original body. -/
theorem layer_ambient (hk : Model.body K) :
    let D := K + closedBall 0 1
    Model.body D ∧ K ⊆ D ∧ InnerSpheres D 1 ∧
      ∀ x ∈ frontier D, 1 ≤ signedSupport K x := by
  let D := K + closedBall (0 : Model.X n) 1
  have hsub : K ⊆ D := fun x hx =>
    mem_add.mpr ⟨x,hx,0,mem_closedBall_self zero_le_one,add_zero x⟩
  have hd : Model.body D :=
    ⟨hk.1.add (isCompact_closedBall _ _),hk.2.1.add (convex_closedBall _ _),
      hk.2.2.mono (interior_mono hsub)⟩
  have hfoot : ∀ x u, Outer D x u → ∃ y, Outer K y u ∧ x = y + u := by
    intro x u ho
    obtain ⟨y,hy,z,hz,hx⟩ := mem_add.mp ho.1
    have hu : u ∈ closedBall (0 : Model.X n) 1 := by
      rw [mem_closedBall,dist_zero_right,ho.2.1]
    have h := ho.2.2 (y+u) (mem_add.mpr ⟨y,hy,u,hu,rfl⟩)
    rw [← hx,add_sub_add_left_eq_sub,inner_sub_right,real_inner_self_eq_norm_sq,ho.2.1] at h
    rw [mem_closedBall,dist_zero_right] at hz
    have he : ‖u-z‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      rw [norm_sub_sq_real,ho.2.1]
      nlinarith only [h,hz,norm_nonneg z]
    have heq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
    have hx' : x = y+u := by rw [heq,hx]
    refine ⟨y,⟨hy,ho.2.1,?_⟩,hx'⟩
    intro p hp
    have hi := ho.2.2 (p+u) (mem_add.mpr ⟨p,hp,u,hu,rfl⟩)
    rwa [hx',add_sub_add_right_eq_sub] at hi
  refine ⟨hd,hsub,?_,?_⟩
  · intro x u ho p hp
    obtain ⟨y,hy,hx⟩ := hfoot x u ho
    rw [hx,one_smul,add_sub_cancel_right,mem_closedBall,dist_eq_norm] at hp
    refine mem_add.mpr ⟨y,hy.1,p-y,?_,by abel⟩
    rwa [mem_closedBall,dist_zero_right]
  · intro x hx
    obtain ⟨u,ho⟩ := frontier_outer hd.1.isClosed hd.2.1 hd.2.2 hx
    obtain ⟨y,hy,hx'⟩ := hfoot x u ho
    refine le_trans ?_ (le_signedSupport hk ho.2.1 x)
    rw [bodySupport_outer hk hy,hx',inner_add_right,real_inner_self_eq_norm_sq,ho.2.1]
    linarith

/-- Any fixed quadratic shift of the scaled speed is uniformly small
on the same compact body. -/
theorem layer_gap (hk : Model.body K) (hψ : Continuous ψ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K + closedBall 0 1, |t*ψ x + a*t^2| < b := by
  have hd := hk.1.add (isCompact_closedBall (0 : Model.X n) 1)
  obtain ⟨B,hB⟩ := hd.exists_bound_of_continuousOn hψ.continuousOn
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * B + |a*t^2| < b :=
    (show Continuous (fun t : ℝ => |t| * B + |a*t^2|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  intro x hx
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,← Real.norm_eq_abs (ψ x)]
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (hB x hx)
    (abs_nonneg t)) _) ht

end Crossing.Contact
