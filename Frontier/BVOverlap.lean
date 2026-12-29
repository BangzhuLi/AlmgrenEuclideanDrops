module

public import Frontier.BVSandwich

@[expose] public section

/-! Positive local concentration from translation loss by averaging over shifts. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {r : ℝ}

theorem overlap_fubini {J : Set (Model.X n)} (hf : volume J ≠ ⊤) (he : MeasurableSet E) :
    IntegrableOn (fun h => ∫ x in J, E.indicator (fun _ => (1 : ℝ)) (x-h))
        (ball (0 : Model.X n) r) ∧
    IntegrableOn (fun x => volume.real (E ∩ ball x r)) J ∧
    (∫ h in ball (0 : Model.X n) r, ∫ x in J, E.indicator (fun _ => (1 : ℝ)) (x-h)) =
      ∫ x in J, volume.real (E ∩ ball x r) := by
  let B := ball (0 : Model.X n) r
  let μ := volume.restrict B
  let ν := volume.restrict J
  let f := fun h x : Model.X n => E.indicator (fun _ => (1 : ℝ)) (x-h)
  have hb : volume B ≠ ⊤ := measure_ball_ne_top
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hb.lt_top⟩
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hf.lt_top⟩
  have hm : Measurable (Function.uncurry f) :=
    (measurable_const.indicator he).comp (measurable_snd.sub measurable_fst)
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖E.indicator (fun _ => (1 : ℝ)) (z.2-z.1)‖ ≤ 1
    by_cases h : z.2-z.1 ∈ E <;> simp [h]
  have hvol (x : Model.X n) : (∫ h in B, f h x) = volume.real (E ∩ ball x r) := by
    have ht (h : Model.X n) :
        B.indicator (fun z => f z x) h =
          (E ∩ ball x r).indicator (fun _ => (1 : ℝ)) (x-h) := by
      have eq : x-h ∈ ball x r ↔ h ∈ B := by
        simp [B,mem_ball,dist_eq_norm]
      by_cases hh : h ∈ B <;> by_cases hx : x-h ∈ E <;> simp [f,hh,hx,eq]
    rw [←integral_indicator measurableSet_ball]
    rw [funext ht]
    rw [integral_sub_left_eq_self _ volume x,integral_indicator (he.inter measurableSet_ball),
      setIntegral_one_eq_measureReal]
  refine ⟨hi.integral_prod_left,?_,?_⟩
  · exact hi.integral_prod_right.congr (ae_of_all ν hvol)
  · rw [integral_integral_swap (f := f) hi]
    exact integral_congr_ae (ae_of_all ν hvol)

end Crossing.Contact
end
