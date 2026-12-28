import Frontier.LossTests
import Frontier.OrientedShift
import Frontier.OrderedPhasePair

/-! Estimates for an exterior starting point z with z-h in the interior
phase. The direction kept in the proof is h = z - y. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E A B : Set (Model.X n)} {x w : Model.X n} {r R a : ℝ}

theorem oriented_local_gain (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hE : volume E ≠ ⊤) (ha : 0 < a) (hR : r+a < R)
    (h : Model.X n) (hh : h ∈ ball 0 a) (hw : inner ℝ h w ≤ 0) :
    volume.real ((Eᶜ ∩ ball x r) ∩ ((fun z => z-h) ⁻¹' E)) ≤
      a * ballTilt E x w R := by
  let v := a⁻¹ • h
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha,inv_mul_le_iff₀ ha,mul_one]
    exact (mem_ball_zero_iff.mp hh).le
  have hd : inner ℝ v w ≤ 0 := by
    rw [show v = a⁻¹ • h from rfl, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw
  have heq : (Eᶜ ∩ ball x r) ∩ ((fun z => z-h) ⁻¹' E) =
      (Eᶜ ∩ ball x r) \ ((fun z => z-a • v) ⁻¹' Eᶜ) := by
    ext z
    simp [v,smul_inv_smul₀ ha.ne']
  rw [heq]
  apply local_loss_of_tests he.1.compl v
  intro φ hφ hs hb hz
  have hle := shifted_test_normal hn hE he hφ hs hb hz v hv hd a ha hR
  have hi₀ := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hi₁ : Integrable (fun y => φ (y+a • v)) volume :=
    (measurePreserving_add_right volume (a • v)).integrable_comp_of_integrable hi₀
  have h₀ := integral_add_compl he.1 hi₀
  have h₁ := integral_add_compl he.1 hi₁
  have h₂ := h₁.trans (integral_add_right_eq_self φ (a • v))
  linarith

theorem oriented_phase_product (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hE : volume E ≠ ⊤) (ha : 0 < a) (hR : r+a < R)
    (hmA : MeasurableSet A) (hA : A ⊆ Eᶜ ∩ ball x r) (hB : B ⊆ E) (hm : MeasurableSet B)
    (hnear : ∀ z ∈ A, ∀ y ∈ B, dist y z < a)
    (horder : ∀ z ∈ A, ∀ y ∈ B, inner ℝ (z - y) w ≤ 0) :
    volume.real A * volume.real B ≤
      volume.real (ball (0 : Model.X n) a) * (a * ballTilt E x w R) :=
  ordered_phase_pair hmA hA hB hm hnear horder
    (mul_nonneg ha.le (integral_nonneg fun _ => norm_nonneg _))
    (oriented_local_gain hn he hE ha hR)

end Crossing.Contact
end
