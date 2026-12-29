module

public import Frontier.SupportGlobal
public import Frontier.SupportFrontier
public import Frontier.UniformSupport
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

variable {c δ : ℝ} {x p u : Model.X n}

def bodySupport (K : Set (Model.X n)) (v : Model.X n) :=
  sSup ((fun x => inner ℝ v x) '' K)

theorem bodySupport_max (hk : Model.body K) (v : Model.X n) :
    ∃ x ∈ K, bodySupport K v = inner ℝ v x ∧ ∀ y ∈ K, inner ℝ v y ≤ inner ℝ v x :=
  hk.1.exists_sSup_image_eq_and_ge (hk.2.2.mono interior_subset)
    (f := fun x => inner ℝ v x) (by fun_prop)

theorem le_bodySupport (hk : Model.body K) (hx : x ∈ K) (v : Model.X n) :
    inner ℝ v x ≤ bodySupport K v := by
  obtain ⟨p,_,he,hm⟩ := bodySupport_max hk v
  exact (hm x hx).trans_eq he.symm

theorem bodySupport_outer (hk : Model.body K) (hu : Outer K p u) :
    bodySupport K u = inner ℝ u p := by
  refine le_antisymm ?_ (le_bodySupport hk hu.1 u)
  obtain ⟨x,hx,he,_⟩ := bodySupport_max hk u
  have h := hu.2.2 x hx
  rwa [he, ← sub_nonpos, ← inner_sub_right]

theorem bodySupport_hom (hk : Model.body K) (r : ℝ) (hr : 0 < r) (v : Model.X n) :
    bodySupport K (r • v) = r * bodySupport K v := by
  obtain ⟨x,hx,he,_⟩ := bodySupport_max hk (r • v)
  obtain ⟨y,hy,hf,_⟩ := bodySupport_max hk v
  apply le_antisymm
  · rw [he,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_bodySupport hk hx v) hr.le
  · rw [hf,← real_inner_smul_left]
    exact le_bodySupport hk hy _

theorem bodySupport_convex (hk : Model.body K) : ConvexOn ℝ univ (bodySupport K) := by
  refine ⟨convex_univ, ?_⟩
  intro v _ w _ a b ha hb _
  obtain ⟨x,hx,he,_⟩ := bodySupport_max hk (a • v + b • w)
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_bodySupport hk hx v) ha)
    (mul_le_mul_of_nonneg_left (le_bodySupport hk hx w) hb)

theorem mem_of_bodySupport (hk : Model.body K) (hs : ∀ v, inner ℝ v x ≤ bodySupport K v) :
    x ∈ K := by
  obtain ⟨y,hy,hm⟩ := exists_norm_eq_iInf_of_complete_convex
    (hk.2.2.mono interior_subset) hk.1.isComplete hk.2.1 x
  obtain ⟨p,hp,he,_⟩ := bodySupport_max hk (x-y)
  have h := hs (x-y)
  rw [he] at h
  have h' := (norm_eq_iInf_iff_real_inner_le_zero hk.2.1 hy).mp hm p hp
  rw [inner_sub_right] at h'
  have ht : ‖x-y‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right]
    exact (sub_le_sub h le_rfl).trans h'
  have hz := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm ht (sq_nonneg _))))
  exact hz.symm ▸ hy

/-- An inball supplies precisely the width condition at the origin. -/
theorem bodySupport_width (hk : Model.body K) (hr : 0 < r)
    (hb : Metric.closedBall p r ⊆ K) (v : Model.X n) :
    inner ℝ v p + r * ‖v‖ ≤ bodySupport K v := by
  by_cases hv : v = 0
  · rw [hv,norm_zero,mul_zero,add_zero]
    exact le_bodySupport hk (hb (Metric.mem_closedBall_self hr.le)) _
  have hp := norm_pos_iff.mpr hv
  let w := r / ‖v‖
  have hw : 0 < w := div_pos hr hp
  have hx : w • v + p ∈ Metric.closedBall p r := by
    rw [Metric.mem_closedBall,dist_add_self_left,norm_smul,Real.norm_eq_abs,abs_of_pos hw,
      show w = r / ‖v‖ from rfl, div_mul_cancel₀ _ hp.ne']
  have h := le_bodySupport hk (hb hx) v
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, show w = r / ‖v‖ from rfl, div_mul_cancel₀ _ hp.ne',add_comm] at h
  exact h

/-- Tangential quadratic gain alone implies convex support after a ball
has been subtracted. The radius is decreased to fit an existing inball. -/
theorem bodySupport_sub_ball (hk : Model.body K) (hc : 0 < c) (hd : 0 < δ)
    (hmid : ∀ u e : Model.X n, ‖u‖ = 1 → ‖e‖ = 1 → inner ℝ u e = 0 →
      ∀ s : ℝ, 0 < s → s < δ → c * s^2 ≤
      bodySupport K (u+s•e) + bodySupport K (u-s•e) - 2*bodySupport K u) :
    ∃ ρ : ℝ, 0 < ρ ∧ ConvexOn ℝ univ (fun v => bodySupport K v - ρ * ‖v‖) := by
  obtain ⟨p,hp⟩ := hk.2.2
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hp)
  have hv := bodySupport_convex hk
  have hm : 0 < min c (8*r) := lt_min hc (by positivity)
  refine ⟨_,div_pos hm (by norm_num : (0:ℝ) < 8),support_sub_norm_convexOn hm hd
    (bodySupport_hom hk) hv ?_ (continuousOn_univ.mp (hv.continuousOn isOpen_univ)) ?_⟩
  · intro u e hu he h s hs hd'
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hmid u e hu he h s hs hd')
  · intro v
    have ha := bodySupport_width hk hr hb v
    have ha' := bodySupport_width hk hr hb (-v)
    rw [inner_neg_left, norm_neg] at ha'
    linarith only [ha,ha',mul_le_mul_of_nonneg_right (min_le_right c (8*r)) (norm_nonneg v)]

end Crossing.Contact
end
