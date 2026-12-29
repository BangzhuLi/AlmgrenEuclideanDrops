module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! A real-valued Fatou bound for nonnegative reverse-transport integrands. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

theorem integral_limit_le_of_nonneg_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {b : ℝ} {c : ℕ → ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] F n)
    (hb : ∀ n, ∫ x, F n x ∂μ ≤ c n) (hc : Tendsto c atTop (𝓝 b))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ 0 ≤ᵐ[μ] f ∧ (∫ x, f x ∂μ) ≤ b := by
  have h0 : 0 ≤ b := ge_of_tendsto hc (Eventually.of_forall fun n =>
    (integral_nonneg_of_ae (hn n)).trans (hb n))
  have hm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).aestronglyMeasurable) ht
  have hf : 0 ≤ᵐ[μ] f := by
    filter_upwards [ht, ae_all_iff.mpr hn] with x hx hx0
    exact ge_of_tendsto hx (Eventually.of_forall hx0)
  have hlim : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ht] with x hx
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hi n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (c n)) atTop := by
        refine liminf_le_liminf ?_
        apply Eventually.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
        exact ENNReal.ofReal_le_ofReal (hb n)
      _ = _ := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc).liminf_eq
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hf).mpr (hlim.trans_lt ENNReal.ofReal_lt_top)⟩,
    hf,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal h0)

theorem integral_limit_le_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {b : ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] F n)
    (hb : ∀ n, ∫ x, F n x ∂μ ≤ b)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ 0 ≤ᵐ[μ] f ∧ (∫ x, f x ∂μ) ≤ b :=
  integral_limit_le_of_nonneg_tendsto (c := fun _ => b) hi hn hb tendsto_const_nhds ht

end Crossing.Contact
end
