import Frontier.ExteriorGlue
import Frontier.PerimeterL1
import Frontier.CenteredExterior

/-! A common bound independent of the chosen aligning translation. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
    {v a L R M m : ℝ}

theorem correlation_controls_tail (hk : Model.body K) (hg : ConvexOn ℝ univ g)
    (hp : Continuous (gradient g))
    (hb : ∀ u, (∫ x in K, inner ℝ (gradient g x) u) = 0)
    (ha : ∀ u, a * ‖u‖ ≤ ∫ x in K, |inner ℝ (gradient g x) u|)
    (he : MeasurableSet E) (hi : IntegrableOn id E) (hv : 0 < v) (hvk : volume.real K = v)
    (hvol : volume E = volume K) (t : Model.X n)
    (hl : ∀ x ∈ K, ‖gradient g x‖ ≤ L) (hr : ∀ x ∈ K, ‖x‖ ≤ R)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hgap : Model.correlation g K E - Model.correlation g K K ≤ M) :
    a/2 * (∫ y in E \ ((fun x => x+t) '' K), ‖y - Model.center E‖) ≤
      2*v*M + 4*(L*R)*v*volume.real (E \ ((fun x => x+t) '' K)) := by
  let C := E ∩ ((fun x => x+t) '' K)
  let D := E \ C
  have hc : C ⊆ E := inter_subset_left
  have hm : MeasurableSet C :=
    he.inter (hk.1.image (continuous_id.add continuous_const)).measurableSet
  have hv' : volume.real C + volume.real D = v := by
    rw [add_comm,show volume.real D = volume.real E - volume.real C from
      measureReal_sdiff hc hm (hvol.trans_ne hk.1.measure_ne_top),sub_add_cancel,measureReal_def,hvol]
    exact hvk
  have hD : D = E \ ((fun x => x+t) '' K) := by ext; simp [D,C]
  have hC : Model.correlation g K K ≤ L*R*v := by
    rw [correlation_self_eq hg hk.1,← hvk]
    exact (abs_le.mp (restrict_score_estimate hk.1.measure_ne_top hl hr)).2
  rw [← hD]
  exact exterior_cost_algebra hv measureReal_nonneg measureReal_nonneg hv'
    (mul_nonneg hL hR) hC hM hgap (exterior_comparison hk hg hp hb ha he hi hv hvk hvol t hl hr)

end Crossing.Contact
end
