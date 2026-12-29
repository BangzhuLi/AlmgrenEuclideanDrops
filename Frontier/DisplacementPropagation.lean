module

public import Frontier.DisplacementAverage
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Translation of compactly supported kernels against integrable
displacements. No smoothness of the displacement or of the target is used. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {F : Set (Model.X n)} {D : ℕ → Model.X n → Model.X n}
    {x y a : Model.X n} {r R C : ℝ} {κ : Model.X n → ℝ}

theorem exists_displacement_kernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ κ : Model.X n → ℝ, ContDiff ℝ 1 κ ∧ tsupport κ ⊆ closedBall 0 r ∧
      (∀ z, 0 ≤ κ z) ∧ ∫ z, κ z = 1 := by
  let φ : ContDiffBump (0 : Model.X n) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hi : Integrable φ volume := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hp : 0 < ∫ z, φ z := by
    rw [integral_pos_iff_support_of_nonneg φ.nonneg' hi, φ.support_eq]
    exact measure_ball_pos volume 0 hr
  let κ : Model.X n → ℝ := fun z => φ z / ∫ t, φ t
  refine ⟨κ, (φ.contDiff (n := 1)).div_const _, ?_, fun z => div_nonneg φ.nonneg hp.le, ?_⟩
  · apply closure_minimal _ isClosed_closedBall
    have hs : Function.support κ ⊆ Function.support φ := by
      intro z hz he
      exact hz (by simp [κ,he])
    exact hs.trans (φ.support_eq.subset.trans ball_subset_closedBall)
  · unfold κ
    rw [integral_div, div_self hp.ne']

/-- Translate the kernel rather than the displacement. The derivative
in the centre is minus the derivative in the integration variable. -/
theorem displacement_average_deriv {d : Model.X n → Model.X n}
    (hi : IntegrableOn d F volume) (hk : ContDiff ℝ 1 κ) (hs : HasCompactSupport κ)
    (x : Model.X n) :
    DifferentiableAt ℝ (displacementAverage F d κ) x ∧
    ∀ v w, inner ℝ (fderiv ℝ (displacementAverage F d κ) x v) w =
      - ∫ z in F, fderiv ℝ (fun t => κ (t-x)) z v * inner ℝ (d z) w := by
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuous hk.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hk one_ne_zero
  let P := fun t z : Model.X n => κ (z-t) • d z
  let Q := fun z : Model.X n => (-fderiv ℝ κ (z-x)).smulRight (d z)
  have hi' : Integrable d (volume.restrict F) := hi
  have hP (t : Model.X n) : Integrable (P t) (volume.restrict F) :=
    hi'.bdd_smul b (hk.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => hb (z-t))
  have hQ : AEStronglyMeasurable Q (volume.restrict F) :=
    (ContinuousLinearMap.smulRightL ℝ (Model.X n) (Model.X n)).continuous₂.comp_aestronglyMeasurable₂
      (((hk.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const)).neg.aestronglyMeasurable)
      hi'.1
  have hB (z t : Model.X n) : ‖P t z - P x z‖ ≤
      ((L : ℝ) * ‖d z‖) * ‖t-x‖ := by
    unfold P
    rw [← sub_smul, norm_smul, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [← dist_eq_norm,dist_sub_left] using hL.norm_sub_le (z-t) (z-x)
  have hd (z : Model.X n) : HasFDerivAt (fun t => P t z) (Q z) x := by
    have h : HasFDerivAt (fun t => κ (z-t)) (-fderiv ℝ κ (z-x)) x := by
      have hh := (hk.differentiable one_ne_zero (z-x)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub z)
      have he : (fderiv ℝ κ (z-x)).comp (-ContinuousLinearMap.id ℝ (Model.X n)) =
          -fderiv ℝ κ (z-x) := by ext v; simp
      rw [he] at hh
      exact hh
    exact h.smul_const (d z)
  obtain ⟨hqi,hder⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := P) (F' := Q) (x₀ := x) (s := univ) (μ := volume.restrict F) univ_mem
    (fun t _ => (hP t).1) (hP x) hQ
    (Eventually.of_forall fun z t _ => hB z t) (hi'.norm.const_mul (L : ℝ))
    (Eventually.of_forall hd)
  refine ⟨hder.differentiableAt, ?_⟩
  intro v w
  let A : (Model.X n →L[ℝ] Model.X n) →L[ℝ] ℝ :=
    (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (Model.X n) v)
  rw [real_inner_comm]
  change A (fderiv ℝ (fun t => ∫ z in F, P t z) x) = _
  rw [hder.fderiv, ← A.integral_comp_comm hqi, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  have hf := ((hk.differentiable one_ne_zero (z-x)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x))
  change inner ℝ w (Q z v) = -(fderiv ℝ (κ ∘ (fun t => id t-x)) z v * inner ℝ (d z) w)
  rw [hf.fderiv]
  simp [Q, real_inner_smul_right, real_inner_comm w (d z)]

private theorem displacement_norm_bound {z : Model.X n} {b : ℝ}
    (h : ∀ w, ‖w‖ ≤ 1 → |inner ℝ z w| ≤ b) : ‖z‖ ≤ b := by
  by_cases hz : z = 0
  · simpa [hz] using h 0 (by simp)
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  have ht := h _ hw
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul, abs_of_pos hp] at ht
  exact ht

/-- For each fixed kernel the weak estimate is uniform over all its
translates in the smaller ball. -/
theorem displacement_average_local (hi : ∀ j, IntegrableOn (D j) F volume)
    (hw : ∀ C : ℝ, 0 < C → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ j (φ : Model.X n → ℝ), ContDiff ℝ 1 φ → tsupport φ ⊆ ball a R →
        (∀ z, |φ z| ≤ C) → ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
          |∫ z in F, fderiv ℝ φ z v * inner ℝ (D j z) w| ≤ ε j)
    (hx : x ∈ ball a (R/2)) (hy : y ∈ ball a (R/2)) (hr : r < R/2)
    (hk : ContDiff ℝ 1 κ) (hs : tsupport κ ⊆ closedBall 0 r) :
    Tendsto (fun j => displacementAverage F (D j) κ x - displacementAverage F (D j) κ y)
      atTop (𝓝 0) := by
  have hc : HasCompactSupport κ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) (subset_closure.trans hs)
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuous hk.continuous
  obtain ⟨ε,hε,htest⟩ := hw (max 1 b) (lt_max_of_lt_left one_pos)
  have hder j t := displacement_average_deriv (hi j) hk hc t
  have hbnd (j : ℕ) (t : Model.X n) (ht : t ∈ ball a (R/2)) :
      ‖fderiv ℝ (displacementAverage F (D j) κ) t‖ ≤ |ε j| := by
    have hsub : tsupport (fun z => κ (z-t)) ⊆ ball a R := by
      have hsub' : Function.support (fun z => κ (z-t)) ⊆ closedBall t r := by
        intro z hz
        have hz' : z-t ∈ tsupport κ := subset_closure hz
        simpa [mem_closedBall, dist_eq_norm] using hs hz'
      refine (closure_minimal hsub' isClosed_closedBall).trans ?_
      intro z hz
      exact mem_ball.mpr ((dist_triangle z t a).trans_lt
        (by linarith only [mem_closedBall.mp hz,mem_ball.mp ht,hr]))
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (abs_nonneg _)
    intro v hv
    refine displacement_norm_bound (fun w hw' => ?_)
    rw [(hder j t).2 v w, abs_neg]
    exact (htest j _ (hk.comp (contDiff_id.sub contDiff_const)) hsub
      (fun z => by rw [← Real.norm_eq_abs]; exact (hb _).trans (le_max_right _ _))
      v w hv.le hw').trans (le_abs_self _)
  refine squeeze_zero_norm (a := fun j => |ε j| * ‖x-y‖) ?_ ?_
  · intro j
    exact (convex_ball a (R/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => (hder j t).1) (hbnd j) hy hx
  · simpa only [abs_zero, zero_mul] using hε.abs.mul_const ‖x-y‖

/-- Propagation through the connected interior. A radius threshold may
depend on the two points. For every smaller fixed radius the limit holds
for every C¹ kernel with that support, even without positivity or mass
normalization. No uniformity in the kernel is asserted. -/
theorem displacement_average_tendsto (hc : Convex ℝ F)
    (hi : ∀ j, IntegrableOn (D j) F volume) (hw : LocalWeakDisplacement F D)
    (hx : x ∈ interior F) (hy : y ∈ interior F) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ κ : Model.X n → ℝ, ContDiff ℝ 1 κ →
      tsupport κ ⊆ closedBall 0 r →
      Tendsto (fun j => displacementAverage F (D j) κ x - displacementAverage F (D j) κ y)
        atTop (𝓝 0) := by
  let P := fun z t : Model.X n =>
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ κ : Model.X n → ℝ, ContDiff ℝ 1 κ →
      tsupport κ ⊆ closedBall 0 r →
      Tendsto (fun j => displacementAverage F (D j) κ z - displacementAverage F (D j) κ t)
        atTop (𝓝 0)
  refine hc.interior.isPreconnected.induction₂ P ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨R,hR,ht⟩ := hw a ha
    have hR' : 0 < R/2 := half_pos hR
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hR')] with t ht'
    unfold P
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR')] with r hr
    intro κ hk hs
    exact displacement_average_local hi ht (mem_ball_self hR') ht' hr hk hs
  · intro z t u _ _ _ hzt htu
    unfold P at *
    filter_upwards [hzt,htu] with r h₁ h₂
    intro κ hk hs
    simpa only [sub_add_sub_cancel, add_zero] using (h₁ κ hk hs).add (h₂ κ hk hs)
  · intro z t _ _ hzt
    unfold P at *
    filter_upwards [hzt] with r h
    intro κ hk hs
    simpa only [neg_sub, neg_zero] using (h κ hk hs).neg

end Crossing.Contact
end
