import Frontier.LocalShift
import Frontier.LossTests

/-! Local one-sided translation loss, equally valid on the possibly
infinite-volume complementary phase. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E J : Set (Model.X n)} {x : Model.X n} {r R a : ℝ}
    {μ : Measure (Model.X n)}

theorem local_bv_loss (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (hμ : IsPerimeterMeasure E μ) (hJ : J = E ∨ J = Eᶜ)
    (v : Model.X n) (hv : ‖v‖ ≤ 1) (ha : 0 < a) (hR : r + a < R) :
    volume.real ((J ∩ ball x r) \ ((fun y => y-a • v) ⁻¹' J)) ≤
      a * μ.real (ball x R) := by
  have hj : MeasurableSet J := by rcases hJ with rfl|rfl; exact he.1; exact he.1.compl
  apply local_loss_of_tests hj v
  intro φ hφ hs hb hz
  have hbound (y) : ‖φ y‖ ≤ 1 := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (hb y).1] using (hb y).2
  have hle : (∫ y in J, φ y) - (∫ y in J, φ (y + a • v)) ≤ a * μ.real (ball x R) := by
    rcases hJ with hj'|hj'
    · rw [hj']
      have h := shifted_test_perimeter_local (x := x) hE he hφ.neg hs.neg
        (fun y => by simpa using hbound y) (fun y hy => by simp [hz y hy]) v hv a ha hR hμ
      simp only [integral_neg] at h
      linarith
    · rw [hj']
      have h := shifted_test_perimeter_local hE he hφ hs hbound hz v hv a ha hR hμ
      have hi₀ := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hs
      have hi₁ : Integrable (fun y => φ (y+a • v)) volume :=
        (measurePreserving_add_right volume (a • v)).integrable_comp_of_integrable hi₀
      have h₀ := integral_add_compl he.1 hi₀
      have h₁ := integral_add_compl he.1 hi₁
      have h₂ := h₁.trans (integral_add_right_eq_self φ (a • v))
      linarith
  exact hle

end Crossing.Contact
end
