module

public import Frontier.FatouBound

@[expose] public section

/-! The excess in Fatou bounds any signed loss for a dominated sequence.
The dominating integrals may vary. No uniform integrability is needed. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H F : ℕ → X → ℝ} {h f : X → ℝ} {P C a : ℝ}

theorem dominated_fatou_defect (hC : 0 ≤ C)
    (hH : ∀ j, Integrable (H j) μ) (hh : Integrable h μ)
    (hp : ∀ j, (∫ x, H j x ∂μ) ≤ P)
    (hF : ∀ j, Integrable (F j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |F j x| ≤ C * H j x)
    (ha : Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 a))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => H j x) atTop (𝓝 (h x)) ∧
      Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ |a - ∫ x, f x ∂μ| ≤ C * (P - ∫ x, h x ∂μ) := by
  have hi (j : ℕ) : Integrable (fun x => C * H j x) μ := (hH j).const_mul C
  have h₁ := integral_limit_le_of_nonneg_tendsto
    (F := fun j x => C * H j x + F j x) (f := fun x => C * h x + f x)
    (fun j => (hi j).add (hF j))
    (fun j => (hb j).mono fun x hx => by
      change 0 ≤ C * H j x + F j x
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp (abs_le.mp hx).1)
    (fun j => by
      rw [integral_add (hi j) (hF j),integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hp j) hC) le_rfl)
    ((tendsto_const_nhds (x := C * P)).add ha)
    (hl.mono fun x hx => (hx.1.const_mul C).add hx.2)
  have h₂ := integral_limit_le_of_nonneg_tendsto
    (F := fun j x => C * H j x - F j x) (f := fun x => C * h x - f x)
    (fun j => (hi j).sub (hF j))
    (fun j => (hb j).mono fun x hx => sub_nonneg.mpr (abs_le.mp hx).2)
    (fun j => by
      rw [integral_sub (hi j) (hF j),integral_const_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (hp j) hC) le_rfl)
    ((tendsto_const_nhds (x := C * P)).sub ha)
    (hl.mono fun x hx => (hx.1.const_mul C).sub hx.2)
  have hf : Integrable f μ := by
    simpa only [Pi.sub_def,add_sub_cancel_left] using h₁.1.sub (hh.const_mul C)
  have hL := h₁.2.2
  have hR := h₂.2.2
  rw [integral_add (hh.const_mul C) hf,integral_const_mul] at hL
  rw [integral_sub (hh.const_mul C) hf,integral_const_mul] at hR
  exact ⟨hf,abs_le.mpr ⟨by linarith only [hL],by linarith only [hR]⟩⟩

end Crossing.Contact
end
