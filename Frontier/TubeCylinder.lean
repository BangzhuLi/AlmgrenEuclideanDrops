module

public import LiMath.Measure.Source
public import Frontier.EulerCharts

@[expose] public section

/-! Null-set transport for a cylinder chart. No measurability of the predicate is required. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

theorem haar_null_lipschitz_image {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {S : Set X} {F : X → X} {L : ℝ≥0}
    (hl : LipschitzOnWith L F S) (hz : μ S = 0) : μ (F '' S) = 0 := by
  have hi := LiMath.Measure.Source.lipschitzOn_image_le μ hl
  rw [hz,mul_zero] at hi
  exact nonpos_iff_eq_zero.mp hi

theorem chart_projection_ae (p : Model.X n) (hu : ‖u‖ = 1)
    {Q : tangentSpace u → Prop} (ha : ∀ᵐ w ∂volume, Q w) :
    ∀ᵐ y ∂volume, Q (chartCoordinate hu (y-p)) := by
  have hb : ∀ᵐ z ∂(volume.prod (volume : Measure ℝ)), Q z.1 :=
    quasiMeasurePreserving_fst.ae ha
  exact (cylinder_measurePreserving p hu).quasiMeasurePreserving.ae hb

theorem tube_split_right (p : Model.X n) (hu : ‖u‖ = 1) (w : tangentSpace u) (t : ℝ) :
    ∃ y, chartCoordinate hu (y-p) = w ∧ inner ℝ u (y-p) = t := by
  let y := (w : Model.X n) + t • u
  have hw : inner ℝ u (w : Model.X n) = 0 := w.property
  have ht : inner ℝ u y = t := by
    unfold y
    rw [inner_add_right,hw,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hu,one_pow,mul_one,zero_add]
  refine ⟨y+p,?_⟩
  rw [add_sub_cancel_right]
  refine ⟨?_,ht⟩
  apply Subtype.ext
  change P u y = (w : Model.X n)
  rw [P_apply,ht]
  exact add_sub_cancel_right _ _

end Crossing.Contact
end
