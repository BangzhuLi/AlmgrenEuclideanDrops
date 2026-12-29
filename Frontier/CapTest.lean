module

public import Frontier.PerimeterTest

@[expose] public section
open Set Filter Metric LiMath.Analysis
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {A : Set (Model.X n)} {u e : Model.X n} {d α D ℓ : ℝ}

/-- Give a field of norm strictly less than one on a compact set compact
support, preserving the original field in a neighbourhood of each point.
One bump cuts off in the range and a second in the domain. -/
theorem test_of_norm_lt_on_compact (hA : IsCompact A)
    {V : Model.X n → Model.X n} (hV : ContDiff ℝ 1 V)
    (h : ∀ x ∈ A, ‖V x‖ < 1) :
    ∃ Z, Model.test Z univ ∧ ∀ x ∈ A, Z =ᶠ[𝓝 x] V := by
  obtain ⟨r,hr,hsub⟩ := hA.isBounded.subset_ball_lt 0 0
  have aux : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ x ∈ A, ‖V x‖ < s := by
    by_cases hne : A.Nonempty
    · obtain ⟨y,hy,hmax⟩ := hA.exists_isMaxOn hne hV.continuous.norm.continuousOn
      obtain ⟨s,hs,hs'⟩ := exists_between (h y hy)
      exact ⟨s,lt_of_le_of_lt (norm_nonneg _) hs,hs',fun _ hx => (hmax hx).trans_lt hs⟩
    · exact ⟨1/2,by norm_num,by norm_num,fun x hx => (hne ⟨x,hx⟩).elim⟩
  obtain ⟨s,hs,hs',ht⟩ := aux
  let b : ContDiffBump (0 : Model.X n) := ⟨r,r+1,hr,lt_add_one _⟩
  let a : ContDiffBump (0 : Model.X n) := ⟨s,1,hs,hs'⟩
  let Z := fun x => b x • (a (V x) • V x)
  refine ⟨Z,⟨b.contDiff.smul ((a.contDiff.comp hV).smul hV),
    b.hasCompactSupport.smul_right,subset_univ _,?_⟩,?_⟩
  · intro x
    by_cases hx : ‖V x‖ < 1
    · unfold Z
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      refine (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) a.le_one).trans hx.le
    · have hz := a.zero_of_le_dist (x := V x) (by rw [dist_zero_right]; exact le_of_not_gt hx)
      simp [Z,hz]
  · intro x hx
    have hax : V x ∈ ball (0 : Model.X n) a.rIn := by
      rw [mem_ball,dist_zero_right]
      exact ht x hx
    filter_upwards [b.eventuallyEq_one_of_mem_ball (hsub hx),
      (hV.continuous.tendsto x).eventually (a.eventuallyEq_one_of_mem_ball hax)] with y hby hay
    change b y = 1 at hby
    change a (V y) = 1 at hay
    simp only [Z,hby,hay,one_smul]

/-- A compactly supported admissible field with prescribed normal component
and divergence throughout a compact cap of tangential half-width ℓ. -/
theorem exists_cap_test (hA : IsCompact A) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : inner ℝ u e = 0) (hw : ∀ x ∈ A, |inner ℝ e x - d| ≤ ℓ)
    (hD : 0 < D) (hstrict : 1 + α^2 * ℓ^2 < D^2) :
    ∃ Z, Model.test Z univ ∧ ∀ x ∈ A,
      inner ℝ u (Z x) = 1 / D ∧ Model.divField Z x = α / D := by
  let V : Model.X n → Model.X n :=
    fun x => D⁻¹ • (u + (α * (inner ℝ e x - d)) • e)
  let T := (innerSL ℝ e).smulRight ((α/D) • e)
  let b := D⁻¹ • u - ((α/D)*d) • e
  have hlin : V = fun y => T y + b := by
    funext y
    change D⁻¹ • (u + (α * (inner ℝ e y - d)) • e) =
      inner ℝ e y • ((α/D) • e) + (D⁻¹ • u - ((α/D)*d) • e)
    simp only [div_eq_mul_inv]
    module
  have hv : ContDiff ℝ 1 V := by
    rw [hlin]
    exact T.contDiff.add contDiff_const
  have hnorm (x : Model.X n) (hx : x ∈ A) : ‖V x‖ < 1 := by
    unfold V
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),inv_mul_lt_iff₀ hD,mul_one]
    apply (sq_lt_sq₀ (norm_nonneg _) hD.le).mp
    rw [norm_add_sq_real,hu,real_inner_smul_right,hue,norm_smul,he,
      Real.norm_eq_abs,mul_one,sq_abs,mul_pow]
    have hs : (inner ℝ e x - d)^2 ≤ ℓ^2 := sq_le_sq.mpr ((hw x hx).trans (le_abs_self ℓ))
    linarith only [hstrict,mul_le_mul_of_nonneg_left hs (sq_nonneg α)]
  obtain ⟨Z,hZ,heq⟩ := test_of_norm_lt_on_compact hA hv hnorm
  refine ⟨Z,hZ,?_⟩
  intro x hx
  constructor
  · rw [(heq x hx).self_of_nhds]
    unfold V
    rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,hue,
      real_inner_self_eq_norm_sq,hu]
    ring
  · have hd : HasFDerivAt V T x := by
      rw [hlin]
      exact T.hasFDerivAt.add_const b
    rw [divField_eq_traceDiv,traceDiv,(heq x hx).fderiv_eq,hd.fderiv]
    change LinearMap.trace ℝ (Model.X n)
      ((innerSL ℝ e).toLinearMap.smulRight ((α/D) • e)) = α / D
    rw [LinearMap.trace_smulRight]
    change inner ℝ e ((α/D) • e) = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]

end Crossing.Contact
end
