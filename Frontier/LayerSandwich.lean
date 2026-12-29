module

public import Frontier.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! Transfer of the first variation of a signed integral by nested
measure comparison. The volume velocities of the two envelopes coincide. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {D K : Set (Model.X n)} {U L H : ℝ → Set (Model.X n)}
    {f : Model.X n → ℝ} {b : ℝ}

/-- Only the added layer needs a uniform bound for the signed weight. -/
theorem layer_integral_abs_sub_le {A B E : Set (Model.X n)} {C : ℝ}
    (hA : MeasurableSet A) (hAB : A ⊆ B) (hBE : B ⊆ E)
    (hE : volume E < ⊤) (hf : IntegrableOn f B volume)
    (hC : 0 ≤ C) (hbound : ∀ x ∈ B \ A, ‖f x‖ ≤ C) :
    |(∫ x in B, f x) - ∫ x in A, f x| ≤ C * (volume.real E - volume.real A) := by
  have hB : volume B < ⊤ := (measure_mono hBE).trans_lt hE
  have hBA : volume (B \ A) < ⊤ := (measure_mono sdiff_subset).trans_lt hB
  rw [← setIntegral_sdiff hA hf hAB, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hBA hbound).trans ?_
  rw [measureReal_sdiff hAB hA hB.ne]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (measureReal_mono hBE hE.ne) le_rfl) hC

theorem layer_sandwich (hD : IsCompact D) (hf : Continuous f)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), MeasurableSet (L t) ∧ MeasurableSet (U t) ∧
      MeasurableSet (H t) ∧ L t ⊆ U t ∧ U t ⊆ H t ∧ H t ⊆ D)
    (hL : Tendsto (fun t => ((∫ x in L t, f x) - ∫ x in K, f x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 b)) {m : ℝ}
    (hl : Tendsto (fun t => (volume.real (L t) - volume.real K) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 m))
    (hh : Tendsto (fun t => (volume.real (H t) - volume.real K) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Tendsto (fun t => ((∫ x in U t, f x) - ∫ x in K, f x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hf.continuousOn
  have hi : IntegrableOn f D volume := hf.continuousOn.integrableOn_compact hD
  have hgap : Tendsto
      (fun t => |M| * ((volume.real (H t) - volume.real (L t)) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [← sub_div, sub_sub_sub_cancel_right, sub_self, mul_zero] using
      (hh.sub hl).const_mul |M|
  have hsmall : Tendsto
      (fun t => ((∫ x in U t, f x) - ∫ x in L t, f x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hgap
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
    obtain ⟨hA, _, _, hAB, hBE, hED⟩ := ht
    have ht0 : 0 < t := ht'
    have hfin : volume (H t) < ⊤ := (measure_mono hED).trans_lt hD.measure_lt_top
    have hBD := hBE.trans hED
    have hbound := layer_integral_abs_sub_le hA hAB hBE hfin
      (hi.mono_set hBD) (abs_nonneg M)
      (fun x hx => (hM x (hBD hx.1)).trans (le_abs_self M))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbound ht0.le
  simpa only [← add_div, sub_add_sub_cancel, zero_add] using hsmall.add hL

end Crossing.Contact
end
