import Frontier.QuadraticWeakTest
import Frontier.SlopeFatou
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


/-- The explicit spatial divergence may grow with the derivative
of f. Its bound A can therefore depend on the test. The slack
coefficient C and every constant in the conclusion remain fixed. -/
theorem quadraticWeakTest_of_compensated {Y : Model.X n → Model.X n}
    {j : Model.X n → ℝ} {δ P C K L : ℝ}
    (hm : MeasurableSet E) (hy : Measurable Y) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (he : IntegrableOn e E volume) (hp : ∀ᵐ y ∂volume.restrict E, 0 ≤ e y)
    (hecost : (∫ y in E, e y) ≤ L*δ) (hslack : P - (∫ y in E, j y) ≤ K*δ)
    (h : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ y, |f y| ≤ 1) →
      ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∃ (A : ℝ) (F : Model.X n → ℝ),
        CompensatedPair (volume.restrict E) P C A j F ∧
        (∀ᵐ y ∂volume.restrict E, |F y - fderiv ℝ f y v * inner ℝ (Y y) w| ≤
          |f y| * D * (Real.sqrt (e y) + e y))) :
    QuadraticWeakTest U (E.indicator Y) ((C*K + (D^2/2+D)*L)*δ) := by
  have ht : QuadraticWeakTest U (E.indicator Y)
      (C * (K*δ) + (D^2/2+D) * ∫ y in E, e y) := by
    refine quadraticWeakTest_of_density hm hD he hp ?_
    intro f hf hc hu h1 v w hv hw
    obtain ⟨A,F,hF,hb⟩ := h f hf hc hu h1 v w hv hw
    let G := fun y => fderiv ℝ f y v * inner ℝ (Y y) w
    have hG : Measurable G :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.mul
        ((show Continuous (fun z : Model.X n => inner ℝ z w) from
          continuous_id.inner continuous_const).measurable.comp hy)
    have hs : Integrable (fun y => f y^2) volume :=
      (hf.continuous.pow 2).integrable_of_hasCompactSupport (by
        simp_rw [sq]
        exact hc.mul_right)
    have hi : IntegrableOn (fun y => F y - G y) E volume := by
      refine ((hs.integrableOn.div_const 2).add (he.const_mul (D^2/2+D))).mono'
        (hF.fint.1.sub hG.aestronglyMeasurable) ?_
      filter_upwards [hp,hb] with y hy' hby
      rw [Real.norm_eq_abs]
      refine hby.trans ?_
      change _ ≤ f y ^ 2 / 2 + (D^2/2+D) * e y
      have hsq := sq_nonneg (|f y| - D * Real.sqrt (e y))
      rw [sub_sq,mul_pow,sq_abs,Real.sq_sqrt hy'] at hsq
      linarith only [hsq,mul_le_mul_of_nonneg_right (h1 y) (mul_nonneg hD hy')]
    have hgi : IntegrableOn G E volume := by
      simpa only [IntegrableOn,Pi.sub_def,sub_sub_cancel] using hF.fint.sub hi
    refine ⟨fun y => F y-G y,hi,hb,?_⟩
    change |(∫ y in E, G y) + (∫ y in E, F y-G y)| ≤ _
    rw [integral_sub hF.fint hgi,add_sub_cancel]
    exact hF.slack.trans (mul_le_mul_of_nonneg_left hslack hC)
  intro f hf hc hu h1 v w hv hw
  refine (ht f hf hc hu h1 v w hv hw).trans ?_
  have h' := mul_le_mul_of_nonneg_left hecost
    (show 0 ≤ D^2/2+D by positivity)
  linarith only [h']


end Crossing.Contact
end
