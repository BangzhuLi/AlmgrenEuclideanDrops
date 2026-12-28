import Frontier.JetScale
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation

/-! Identification of the density of a positive weak directional derivative. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U : Set (Model.X n)} {Y : Model.X n → Model.X n}
    {v w x : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    {μ : Measure (Model.X n)} {f : Model.X n → ℝ}

variable [IsLocallyFiniteMeasure μ] {S : Set (Model.X n)}

theorem DirectionalMeasureOn.density_eq (hm : DirectionalMeasureOn U Y v w μ)
    (hu : U ∈ 𝓝 x) (hs : ∀ᵐ y ∂volume, y ∈ U → y ∈ S)
    (ha : 0 ≤ inner ℝ (A v) w) (hd : HasFDerivWithinAt Y A S x)
    {d : ℝ} (hl : Tendsto (fun r => μ.real (closedBall x r) / volume.real (closedBall x r))
      (𝓝[>] (0:ℝ)) (𝓝 d)) : d = inner ℝ (A v) w := by
  have h1 : Tendsto (fun θ : ℝ => (1+θ)^n) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_add 1).pow n
  have h2 : Tendsto (jetScaleError v w) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (jetScaleError v w) := by unfold jetScaleError; fun_prop
    simpa [jetScaleError] using (hc.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply le_antisymm
  · have hi := h1.mul (h2.const_add (inner ℝ (A v) w))
    rw [add_zero, one_mul] at hi
    apply ge_of_tendsto hi
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact le_of_tendsto hl ((hm.shrinking hu hs ha hd hθ).mono fun _ h => h.1)
  have hi := h1.mul (h2.const_add d)
  rw [add_zero, one_mul] at hi
  apply ge_of_tendsto hi
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  change 0 < θ at hθ
  have ht : Tendsto (fun t : ℝ => (1+θ)*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).const_mul (1+θ)
    filter_upwards [self_mem_nhdsWithin] with t h
    change 0 < (1+θ)*t
    exact mul_pos (by positivity) (show 0 < t from h)
  exact ge_of_tendsto (((hl.comp ht).add_const (jetScaleError v w θ)).const_mul ((1+θ)^n))
    ((hm.shrinking hu hs ha hd hθ).mono fun _ h => h.2)

theorem DirectionalMeasureOn.ae_density (hm : DirectionalMeasureOn U Y v w μ)
    (hu : IsOpen U) (hs : ∀ᵐ y ∂volume, y ∈ U → y ∈ S)
    (H : Model.X n → Model.X n →L[ℝ] Model.X n)
    (hh : ∀ᵐ x ∂volume, x ∈ U →
      0 ≤ inner ℝ (H x v) w ∧ HasFDerivWithinAt Y (H x) S x) :
    ∀ᵐ x ∂volume, x ∈ U → (μ.rnDeriv volume x).toReal = inner ℝ (H x v) w := by
  filter_upwards [hh,Measure.rnDeriv_lt_top μ volume,
    (Besicovitch.vitaliFamily volume).ae_tendsto_rnDeriv μ] with x hx ht hl
  intro hxU
  apply hm.density_eq (hu.mem_nhds hxU) hs (hx hxU).1 (hx hxU).2
  simpa only [Function.comp_def,Measure.real,ENNReal.toReal_div] using
    (ENNReal.tendsto_toReal ht.ne).comp (hl.comp (Besicovitch.tendsto_filterAt _ _))

end Crossing.Contact
end
