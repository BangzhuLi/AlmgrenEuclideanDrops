import Frontier.SmallBallMask
import Frontier.PolarCutoff

/-! Absorb the tilt on outer closed balls, then decrease the outer
radius to the selected radius. The limiting sphere can have positive
perimeter measure. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E A : Set (Model.X n)} {x v : Model.X n}
    {r s t c h : ℝ}

variable {N : Model.X n → Model.X n} {μ : Measure (Model.X n)}

theorem small_ball_tilt_radius (he : Model.finitePerimeter E)
    (hN : IsPerimeterNormal E μ N) (hx : x ∈ reducedBoundary E) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 < t → t < R →
      1 - inner ℝ (outerNormal E x) (⨍ y in closedBall x t, N y ∂μ) ≤ 1/2 := by
  obtain ⟨hv,hl⟩ := hN.precise he hx
  have ht : Tendsto (fun r => 1 - inner ℝ (outerNormal E x) (⨍ y in closedBall x r, N y ∂μ))
      (𝓝[>] 0) (𝓝 0) := by
    have hd := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := outerNormal E x)).inner (𝕜 := ℝ) hl)
    rwa [real_inner_self_eq_norm_sq,hv,one_pow,sub_self] at hd
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  exact ⟨δ,hδ,fun t ht ht' => le_of_lt (hb (show t ∈ Ioo 0 δ from ⟨ht,ht'⟩))⟩

theorem small_ball_outer_flux (he : Model.finitePerimeter E)
    (hN : IsPerimeterNormal E μ N) (hA : A ∈ ({E,Eᶜ} : Set (Set (Model.X n))))
    (hv : ‖v‖ = 1) (ht : 0 < t) (hh : 0 < h)
    (hsmall : 1 - inner ℝ v (⨍ y in closedBall x (t+h), N y ∂μ) ≤ 1/2)
    (hshell : volume.real (A ∩ (closedBall x (t+h) \ closedBall x t)) ≤ c*h) :
    μ.real (closedBall x t) ≤ 2*c + 1/2 * μ.real (closedBall x (t+h)) := by
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  obtain ⟨f,hf,hc,hb,h1,h0,hd⟩ := small_ball_mask x ht hh
  let V := fun y => f y • v
  have hV : Model.test V univ := by
    refine ⟨hf.smul contDiff_const,hc.smul_right,subset_univ _,?_⟩
    intro y
    unfold V
    rw [norm_smul,Real.norm_of_nonneg (hb y).1,hv,mul_one]
    exact (hb y).2
  have hdiv : traceDiv V = fun y => fderiv ℝ f y v := by
    funext y
    unfold V traceDiv
    rw [((hf.differentiable one_ne_zero y).hasFDerivAt.smul_const v).fderiv]
    exact LinearMap.trace_smulRight (fderiv ℝ f y).toLinearMap v
  refine (polar_cutoff_estimate hN.measurable hN.unit hv measurableSet_closedBall
    (closedBall_subset_closedBall (le_add_of_nonneg_right hh.le)) hf.continuous hb h1 h0).trans ?_
  rw [← hN.gauss V hV.1 ⟨1,hV.2.2.2⟩ (compact_flux_field E hV).2.2,hdiv]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hsmall measureReal_nonneg)
  refine (small_ball_directional_bound he.1 hA hf hc hv hd).trans ?_
  refine (mul_le_mul_of_nonneg_right hshell (by positivity : 0 ≤ 2/h)).trans_eq ?_
  field_simp

theorem small_ball_shell_mass (he : Model.finitePerimeter E)
    (hN : IsPerimeterNormal E μ N) (hA : A ∈ ({E,Eᶜ} : Set (Set (Model.X n))))
    (hv : ‖v‖ = 1) (ht : 0 < t)
    (hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ),
      1 - inner ℝ v (⨍ y in closedBall x (t+h), N y ∂μ) ≤ 1/2)
    (hshell : ∀ᶠ h in 𝓝[>] (0:ℝ),
      volume.real (A ∩ (closedBall x (t+h) \ closedBall x t)) ≤ c*h) :
    μ.real (closedBall x t) ≤ 4*c := by
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  have hr : Tendsto (fun s => μ.real (closedBall x s)) (𝓝[>] t) (𝓝 (μ.real (closedBall x t))) := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using
      reduced_ball_integral_right (μ := μ) (integrable_const (1:ℝ)) x t
  have ha : Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [add_zero] using
        (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_add t
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right t hh
  have hlim := ((hr.comp ha).const_mul ((1:ℝ)/2)).const_add (2*c)
  have hle : μ.real (closedBall x t) ≤ 2*c + 1/2 * μ.real (closedBall x t) := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,hsmall,hshell] with h hh hsm hsh
    exact small_ball_outer_flux he hN hA hv ht hh hsm hsh
  linarith only [hle]

end Crossing.Contact
end
