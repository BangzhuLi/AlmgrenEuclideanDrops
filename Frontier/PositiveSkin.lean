module

public import Frontier.FiniteSkin

@[expose] public section
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

/-- Surface measure cannot vanish on a rolling body. The estimate uses
an actual tangent disk in the projection of the boundary. -/
theorem rolling_surface_pos (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) :
    0 < hausdorffMeasure ((n-1 : ℕ) : ℝ) (frontier K) := by
  obtain ⟨u,hmax⟩ := signedSupport_max hn hk 0
  let p := (0 : Model.X n) - signedSupport K 0 • u
  have hp : Outer K p u := signedMax_outer hk hmax
  let L := chartCoordinate hp.2.1
  let F := fun x => L (x-p)
  have hl : LipschitzWith ‖L‖₊ F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (L.lipschitzWith.dist_le_mul (x-p) (y-p)).trans_eq
      (by rw [dist_sub_right])
  have sub : ball (0 : tangentSpace u) (r/4) ⊆ F '' frontier K :=
    fun w hw => ⟨_,(chartSurface_local hn hk h hp hr).1 w hw,chartCoordinate_surface hp w⟩
  rw [← tangentSpace_dim hp.2.1]
  let d : ℝ := Module.finrank ℝ (tangentSpace u)
  have hm : 0 < hausdorffMeasure d (ball (0 : tangentSpace u) (r/4)) :=
    measure_ball_pos (hausdorffMeasure (Module.finrank ℝ (tangentSpace u))) 0 (by positivity)
  have hb := hl.hausdorffMeasure_image_le (d := d) (by unfold d; positivity) (frontier K)
  by_contra! he
  have hz : hausdorffMeasure d (frontier K) = 0 := nonpos_iff_eq_zero.mp he
  rw [hz,mul_zero] at hb
  exact hm.not_ge ((measure_mono sub).trans hb)

end Crossing.Contact
end
