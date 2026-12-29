module

public import Frontier.FatouBound

@[expose] public section

/-! Signed compensated passage on a fixed finite measure. Stability under
a second limit is used for the independent smoothing of the inverse map. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P C A : ℝ} {H F : ℕ → X → ℝ} {h f : X → ℝ}

/-- The constant offset bounds the explicit spatial derivative. It does
not appear in the bound for the integral. -/
structure CompensatedPair (μ : Measure X) (P C A : ℝ) (h f : X → ℝ) : Prop where
  hint : Integrable h μ
  fint : Integrable f μ
  majorant : ∀ᵐ x ∂μ, |f x| ≤ C * h x + A
  slack : |∫ x, f x ∂μ| ≤ C * (P - ∫ x, h x ∂μ)

/-- No convergence of the individual integrals, and no uniform integrable
majorant for the approximating densities, is required. -/
theorem CompensatedPair.limit [IsFiniteMeasure μ]
    (hi : ∀ i, CompensatedPair μ P C A (H i) (F i))
    (hh : Integrable h μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i => H i x) atTop (𝓝 (h x)) ∧
      Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    CompensatedPair μ P C A h f := by
  let D := ∫ _ : X, A ∂μ
  have hA : Integrable (fun _ : X => A) μ := integrable_const A
  have hm (i : ℕ) : Integrable (fun x => C * H i x + A) μ :=
    ((hi i).hint.const_mul C).add hA
  have hs : Integrable (fun x => C * h x + A) μ := (hh.const_mul C).add hA
  have h₁ := integral_limit_le_of_nonneg (μ := μ) (b := C * P + D)
    (F := fun i x => C * H i x + A + F i x) (f := fun x => C * h x + A + f x)
    (fun i => (hm i).add (hi i).fint)
    (fun i => (hi i).majorant.mono fun x hx => by
      change 0 ≤ C * H i x + A + F i x
      linarith only [(abs_le.mp hx).1])
    (fun i => by
      rw [integral_add (hm i) (hi i).fint,integral_add ((hi i).hint.const_mul C) hA,
        integral_const_mul]
      unfold D
      linarith only [(abs_le.mp (hi i).slack).2])
    (hl.mono fun _ hx => ((hx.1.const_mul C).add tendsto_const_nhds).add hx.2)
  have h₂ := integral_limit_le_of_nonneg (μ := μ) (b := C * P + D)
    (F := fun i x => C * H i x + A - F i x) (f := fun x => C * h x + A - f x)
    (fun i => (hm i).sub (hi i).fint)
    (fun i => (hi i).majorant.mono fun _ hx => sub_nonneg.mpr (abs_le.mp hx).2)
    (fun i => by
      rw [integral_sub (hm i) (hi i).fint,integral_add ((hi i).hint.const_mul C) hA,
        integral_const_mul]
      unfold D
      linarith only [(abs_le.mp (hi i).slack).1])
    (hl.mono fun _ hx => ((hx.1.const_mul C).add tendsto_const_nhds).sub hx.2)
  have hf : Integrable f μ := by
    simpa only [Pi.sub_def,add_sub_cancel_left] using h₁.1.sub hs
  refine ⟨hh,hf,?_,?_⟩
  · filter_upwards [h₁.2.1,h₂.2.1] with x hx hy
    change 0 ≤ C * h x + A + f x at hx
    exact abs_le.mpr ⟨by linarith only [hx],sub_nonneg.mp hy⟩
  have hl' := h₁.2.2
  have hr' := h₂.2.2
  rw [integral_add hs hf,integral_add (hh.const_mul C) hA,integral_const_mul] at hl'
  rw [integral_sub hs hf,integral_add (hh.const_mul C) hA,integral_const_mul] at hr'
  unfold D at hl' hr'
  exact abs_le.mpr ⟨by linarith only [hr'],by linarith only [hl']⟩

end Crossing.Contact
end
