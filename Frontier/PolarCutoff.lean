import Frontier.ReducedBoundary
import Frontier.DivergenceCutoff

/-! The mass inside a ball is bounded by one smooth flux plus a
larger-ball tilt excess. No rectifiability or density bound is used. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {μ : Measure (Model.X n)} {N : Model.X n → Model.X n} {x : Model.X n}

theorem polar_cutoff_estimate [IsFiniteMeasure μ]
    (hN : Measurable N) (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1)
    {v : Model.X n} (hv : ‖v‖ = 1) {S T : Set (Model.X n)}
    (hs : MeasurableSet S) (hst : S ⊆ T)
    {f : Model.X n → ℝ} (hf : Continuous f) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (h1 : ∀ y ∈ S, f y = 1) (h0 : ∀ y ∉ T, f y = 0) :
    μ.real S ≤ (∫ y, inner ℝ (N y) (f y • v) ∂μ) +
      (1 - inner ℝ v (⨍ y in T, N y ∂μ)) * μ.real T := by
  let L : Model.X n →L[ℝ] ℝ := innerSL ℝ v
  have hi := reduced_normal_integrable hN hu
  have hl : Integrable (fun y => L (N y)) μ := L.integrable_comp hi
  have hfl := hl.bdd_mul (c := 1) hf.aestronglyMeasurable (Eventually.of_forall fun y =>
    by rw [Real.norm_of_nonneg (hb y).1]; exact (hb y).2)
  have hD : Integrable (fun y => 1 - L (N y)) μ := (integrable_const _).sub hl
  have he : (∫ y, inner ℝ (N y) (f y • v) ∂μ) = ∫ y in T, f y * L (N y) ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [h0 y hy,zero_mul])]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change inner ℝ (N y) (f y • v) = f y * L (N y)
    rw [real_inner_smul_right,real_inner_comm]
    rfl
  have hD' : (∫ y in T, 1 - L (N y) ∂μ) =
      (1 - inner ℝ v (⨍ y in T, N y ∂μ)) * μ.real T := by
    rw [integral_sub (integrable_const _) hl.integrableOn, setIntegral_const,
      L.integral_comp_comm hi.integrableOn, ← measure_smul_setAverage N (measure_ne_top μ T),
      map_smul,smul_eq_mul,smul_eq_mul]
    change μ.real T * 1 - μ.real T * inner ℝ v _ = _
    ring
  rw [he,← hD',← integral_add hfl.integrableOn hD.integrableOn,
    ← integral_indicator_one hs, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := T) (f := S.indicator (1 : Model.X n → ℝ))
      (fun y hy => indicator_of_notMem (mt (@hst y) hy) _)]
  have hI : Integrable (S.indicator (1 : Model.X n → ℝ)) μ := (integrable_const _).indicator hs
  apply integral_mono_ae hI.integrableOn (hfl.integrableOn.add hD.integrableOn)
  filter_upwards [ae_restrict_of_ae hu] with y hy
  have hb' : L (N y) ≤ 1 :=
    (real_inner_le_norm v (N y)).trans (by rw [hv,hy,one_mul])
  simp only [Pi.add_apply]
  by_cases hy' : y ∈ S
  · rw [indicator_of_mem hy',h1 y hy',Pi.one_apply]
    linarith
  · rw [indicator_of_notMem hy']
    nlinarith [(hb y).1,mul_nonneg (sub_nonneg.mpr (hb y).2) (sub_nonneg.mpr hb')]

theorem perimeter_ball_tilt_bound (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {E : Set (Model.X n)} {μ : Measure (Model.X n)}
      {N : Model.X n → Model.X n}, Model.finitePerimeter E → IsPerimeterNormal E μ N →
      ∀ (x v : Model.X n), ‖v‖ = 1 → ∀ r : ℝ, 0 < r →
        μ.real (closedBall x r) ≤ A * r ^ (n-1) +
          (1 - inner ℝ v (⨍ y in closedBall x (2*r), N y ∂μ)) * μ.real (closedBall x (2*r)) := by
  obtain ⟨A,hA,h⟩ := exists_divergence_cutoff hn
  refine ⟨A,hA,?_⟩
  intro E μ N he hN x v hv r hr
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  obtain ⟨f,hf,hb,h1,h0,ht,hd⟩ := h x v hv r hr
  refine (polar_cutoff_estimate hN.measurable hN.unit hv measurableSet_closedBall
    (closedBall_subset_closedBall (by linarith : r ≤ 2*r)) hf hb h1 h0).trans ?_
  rw [← hN.gauss _ ht.1 ⟨1,ht.2.2.2⟩ (compact_flux_field E ht).2.2]
  exact add_le_add (hd E) le_rfl

end Crossing.Contact
end
