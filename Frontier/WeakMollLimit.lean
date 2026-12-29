module

public import Frontier.WeakBasis
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


private theorem moll_average_error {p : Model.X n → ℝ} {C : ℝ}
    (hz : Measurable Z) (hb : ∀ x, ‖Z x‖ ≤ B)
    (hp : Integrable p volume) (hn : ∀ z, 0 ≤ p z)
    (hm : ∫ z, p z = 1) (hs : Function.support p ⊆ ball 0 1)
    (hc : ∀ z, ‖p z‖ ≤ C) (hr : 0 < r) (x : Model.X n) :
    ‖moll volume p Z r x-Z x‖ ≤
      (C * volume.real (ball (0 : Model.X n) 1)) *
        ⨍ y in closedBall x r, ‖Z y-Z x‖ := by
  let F := fun z => ‖Z (x-r • z)-Z x‖
  let G := (closedBall x r).indicator (fun y => ‖Z y-Z x‖)
  let H := (closedBall (0 : Model.X n) 1).indicator F
  have hF : IntegrableOn F (closedBall 0 1) volume := by
    refine (integrableOn_const (C := 2*B) (isCompact_closedBall _ _).measure_ne_top).mono' ?_ ?_
    · exact (show Measurable F by unfold F; fun_prop).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      unfold F
      rw [norm_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans (by linarith))
  have hH : Integrable H volume := (integrable_indicator_iff measurableSet_closedBall).mpr hF
  have heq (z) : H z = G (x-r • z) := by
    unfold H G F
    have he : x-r • z ∈ closedBall x r ↔ z ∈ closedBall (0 : Model.X n) 1 := by
      rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
        norm_smul,Real.norm_of_nonneg hr.le,mem_closedBall_zero_iff]
      simpa only [mul_one] using (mul_le_mul_iff_right₀ hr (b := ‖z‖) (c := 1))
    by_cases hz' : z ∈ closedBall (0 : Model.X n) 1
    · rw [indicator_of_mem hz',indicator_of_mem (he.mpr hz')]
    · rw [indicator_of_notMem hz',indicator_of_notMem (mt he.mp hz')]
  have hsg : (∫ z, H z) = volume.real (ball (0 : Model.X n) 1) *
      ⨍ y in closedBall x r, ‖Z y-Z x‖ := by
    simp_rw [heq]
    rw [Measure.integral_comp_smul_of_nonneg (hR := hr.le) volume (fun z => G (x-z)) r,
      integral_sub_left_eq_self G volume x,smul_eq_mul,setAverage_eq,
      Measure.addHaar_real_closedBall volume x hr.le,smul_eq_mul]
    unfold G
    rw [integral_indicator measurableSet_closedBall]
    have hvol : 0 < volume.real (ball (0 : Model.X n) 1) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
        ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    field_simp
  have hz' : moll volume p Z r x-Z x =
      ∫ z, p z • Z (x-r • z)-p z • Z x := by
    rw [integral_sub (bounded_moll_integrable hz hb hp hn r x) (hp.smul_const (Z x)),
      integral_smul_const,hm,one_smul]
    rfl
  rw [hz']
  refine (norm_integral_le_of_norm_le (hH.const_mul C) ?_).trans_eq ?_
  · refine Eventually.of_forall fun z => ?_
    rw [← smul_sub,norm_smul]
    by_cases h : z ∈ closedBall (0 : Model.X n) 1
    · unfold H F
      rw [indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _)
    · have h0 : p z = 0 := by
        by_contra h'
        exact h (ball_subset_closedBall (hs h'))
      simp [h0,H,h]
  · rw [integral_const_mul,hsg,mul_assoc]

/-- The fixed nonnegative compact kernel converges at almost every
point of a bounded measurable field, without continuity of that field. -/
theorem bounded_moll_tendsto_ae {p : Model.X n → ℝ}
    (hz : Measurable Z) (hb : ∀ x, ‖Z x‖ ≤ B)
    (hp : Continuous p) (hn : ∀ z, 0 ≤ p z)
    (hm : ∫ z, p z = 1) (hs : Function.support p ⊆ ball 0 1)
    {ρ : ℕ → ℝ} (hr : ∀ j, 0 < ρ j) (ht : Tendsto ρ atTop (𝓝[>] 0)) :
    ∀ᵐ x ∂volume, Tendsto (fun j => moll volume p Z (ρ j) x) atTop (𝓝 (Z x)) := by
  have hcomp : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuous hp
  have hi := hp.integrable_of_hasCompactSupport (μ := volume) hcomp
  have hz' : LocallyIntegrable Z volume := by
    refine locallyIntegrable_iff.mpr fun K hk => ?_
    exact (integrableOn_const (C := B) hk.measure_ne_top).mono' hz.aestronglyMeasurable
      (Eventually.of_forall hb)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hz' 1] with x hx
  have hav := hx (fun _ => x) ρ ht (Eventually.of_forall fun i =>
    mem_closedBall_self (by simpa using (hr i).le))
  have ha := hav.const_mul (C * volume.real (ball (0 : Model.X n) 1))
  rw [mul_zero] at ha
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ha
  rw [dist_eq_norm]
  exact moll_average_error hz hb hi hn hm hs hC (hr j) x


end Crossing.Contact
end
