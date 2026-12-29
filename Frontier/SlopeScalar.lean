module

public import Frontier.SmoothScalar
public import Frontier.SlopeCoreTest

@[expose] public section

/-! Uniformly approximate the scalar weight while preserving its two
bounds. Only the source marginal is used in the limiting integral. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

theorem smooth_bounded_weight (hg : LipschitzWith B g) (hM : ∀ z, ‖g z‖ ≤ M) :
    ∃ f : ℕ → Model.X n → ℝ, (∀ i, ContDiff ℝ 1 (f i)) ∧
      (∀ i z, ‖f i z‖ ≤ M) ∧ (∀ i z, ‖fderiv ℝ (f i) z‖ ≤ B) ∧
      ∀ z, Tendsto (fun i => f i z) atTop (𝓝 (g z)) := by
  have h₁ : LipschitzWith B (fun z => 1 - g z) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_sub_left] using hg.dist_le_mul x y
  have h₂ : ∀ z, |1 - (1 - g z)| ≤ M := by
    intro z
    rw [sub_sub_cancel,← Real.norm_eq_abs]
    exact hM z
  choose u hu hl hb he using fun i : ℕ => smooth_scalar h₁ h₂
    (show 0 < 1 / ((i : ℝ) + 1) by positivity)
  refine ⟨fun i z => 1 - u i z,fun i => contDiff_const.sub ((hu i).of_le (by norm_num)),
    fun i z => by rw [Real.norm_eq_abs]; exact hb i z,?_,?_⟩
  · intro i z
    have h' : LipschitzWith B (fun z => 1 - u i z) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa only [dist_sub_left] using (hl i).dist_le_mul x y
    exact norm_fderiv_le_of_lipschitz ℝ h'
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.dist_eq,show 1 - u i z - g z = -(u i z - (1-g z)) by ring,abs_neg]
  exact he i z

theorem smooth_weight_transfer {Y : Model.X n → Model.X n}
    (hk : IsCompact K) (hY : AEMeasurable Y (volume.restrict K))
    (hV : ContDiff ℝ 1 V) (hg : LipschitzWith B g) (hM : ∀ z, ‖g z‖ ≤ M)
    (h : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, ‖fderiv ℝ f z‖ ≤ B) →
        |∫ x in K, f (Y x - x) * Model.divField V x| ≤ d) :
    |∫ x in K, g (Y x - x) * Model.divField V x| ≤ d := by
  obtain ⟨f,hf,hb,hl,ht⟩ := smooth_bounded_weight hg hM
  have hv : Continuous (Model.divField V) := by
    rw [show Model.divField V = traceDiv V from funext (divField_eq_traceDiv V)]
    exact traceDiv_continuous_C1 hV
  have hi := (hv.continuousOn.integrableOn_compact hk (μ := volume)).norm.const_mul M
  have hm (i : ℕ) : AEStronglyMeasurable (fun x => f i (Y x - x) * Model.divField V x)
      (volume.restrict K) :=
    (((hf i).continuous.measurable.comp_aemeasurable
      (hY.sub aemeasurable_id)).mul hv.measurable.aemeasurable).aestronglyMeasurable
  have ht' := tendsto_integral_of_dominated_convergence
    (f := fun x => g (Y x - x) * Model.divField V x)
    (fun x => M * ‖Model.divField V x‖) hm hi
    (fun i => Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb i _) (norm_nonneg _))
    (Eventually.of_forall fun x => (ht _).mul_const _)
  exact le_of_tendsto ht'.abs (Eventually.of_forall fun i => h (f i) (hf i) (hb i) (hl i))

end Crossing.Contact
end
