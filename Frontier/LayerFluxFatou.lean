module

public import Frontier.FatouBound

@[expose] public section

/-! One-sided compensated passage with a prescribed nonzero flux. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P C A I : ℝ} {H F : ℕ → X → ℝ} {h f : X → ℝ}

/-- The constant offset bounds the explicit spatial derivative. It does
not appear in the bound for the integral. -/
structure LayerFluxPair (μ : Measure X) (P C A I : ℝ) (h f : X → ℝ) : Prop where
  hint : Integrable h μ
  fint : Integrable f μ
  majorant : ∀ᵐ x ∂μ, f x ≤ C * h x + A
  slack : I ≤ C * (P - ∫ x, h x ∂μ) + ∫ x, f x ∂μ

/-- No convergence of the individual integrals, and no uniform integrable
majorant for the approximating densities, is required. -/
theorem LayerFluxPair.limit [IsFiniteMeasure μ]
    (hi : ∀ i, LayerFluxPair μ P C A I (H i) (F i))
    (hh : Integrable h μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i => H i x) atTop (𝓝 (h x)) ∧
      Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    LayerFluxPair μ P C A I h f := by
  let D := ∫ _ : X, A ∂μ
  have hA : Integrable (fun _ : X => A) μ := integrable_const A
  have hm (i : ℕ) : Integrable (fun x => C * H i x + A) μ :=
    ((hi i).hint.const_mul C).add hA
  have hs : Integrable (fun x => C * h x + A) μ := (hh.const_mul C).add hA
  have h₂ := integral_limit_le_of_nonneg (μ := μ) (b := C * P + D - I)
    (F := fun i x => C * H i x + A - F i x) (f := fun x => C * h x + A - f x)
    (fun i => (hm i).sub (hi i).fint)
    (fun i => (hi i).majorant.mono fun _ hx => sub_nonneg.mpr hx)
    (fun i => by
      rw [integral_sub (hm i) (hi i).fint,integral_add ((hi i).hint.const_mul C) hA,
        integral_const_mul]
      unfold D
      linarith only [(hi i).slack])
    (hl.mono fun _ hx => ((hx.1.const_mul C).add tendsto_const_nhds).sub hx.2)
  have hf : Integrable f μ := by
    simpa only [Pi.sub_def,sub_sub_cancel] using hs.sub h₂.1
  refine ⟨hh,hf,h₂.2.1.mono fun _ hx => sub_nonneg.mp hx,?_⟩
  have hlim := h₂.2.2
  rw [integral_sub hs hf,integral_add (hh.const_mul C) hA,integral_const_mul] at hlim
  unfold D at hlim
  linarith only [hlim]

end Crossing.Contact
end
