import Frontier.DensityKernel
import Frontier.WeightedKernel

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

variable {ζ : Model.X n → ℝ} {m τ : Measure (Model.X n)} {S Ω : Set (Model.X n)}
    {s : ℕ → ℝ} {G : Model.X n → ℝ≥0∞} {a : Model.X n → ℝ}

/-- No absolute continuity of the singular trace with respect to area
is needed. The two masses are kept separate. -/
theorem two_trace_masses_le (hB : MeasurableSet (reducedBoundary E))
    (hG : Measurable G)
    (hi : ∀ x ∈ S ∩ volumeDensityOne E, G x = 1)
    (hb : ∀ x ∈ S ∩ reducedBoundary E, G x = 1/2) :
    τ (S ∩ volumeDensityOne E) + (1/2 : ℝ≥0∞) * τ (S ∩ reducedBoundary E) ≤
      ∫⁻ x, G x ∂τ := by
  have hsub : S ∩ volumeDensityOne E ⊆ (reducedBoundary E)ᶜ := by
    intro x hx hx'
    have h := (hi x hx).symm.trans (hb x ⟨hx.1,hx'⟩)
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at h'
    norm_num at h'
  rw [← lintegral_add_compl G hB,add_comm]
  apply add_le_add
  · rw [← setLIntegral_const]
    exact (setLIntegral_mono hG (fun x hx => (hb x hx).ge)).trans
      (lintegral_mono_set inter_subset_right)
  · refine le_trans ?_ (lintegral_mono_set hsub)
    simpa only [setLIntegral_const,one_mul] using
      (setLIntegral_mono (μ := τ) (s := S ∩ volumeDensityOne E)
        (f := fun _ => 1) hG fun x hx => (hi x hx).ge)

theorem weighted_trace_ac_le (hΩ : ∀ᵐ x ∂volume.restrict E, x ∈ Ω)
    (ha : Measurable a) (hp : ∀ x, 0 ≤ ζ x)
    (hG : Measurable G) (hg : ∀ x ∈ volumeDensityOne E, G x = ENNReal.ofReal (ζ x)) :
    (∫⁻ y in E, ENNReal.ofReal (ζ y * a y)) ≤
      ∫⁻ y, G y ∂(volume.restrict Ω).withDensity (fun y => ENNReal.ofReal (a y)) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ ha.ennreal_ofReal hG]
  have hm : volume.restrict E ≤ volume.restrict Ω := by
    rw [← Measure.restrict_eq_self_of_ae_mem hΩ]
    exact Measure.restrict_mono Subset.rfl Measure.restrict_le_self
  refine le_trans ?_ (lintegral_mono' hm le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_volumeDensityOne E] with x hx
  rw [Pi.mul_apply,hg x hx,ENNReal.ofReal_mul (hp x),mul_comm]

end Crossing.Contact
end
