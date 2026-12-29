module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

/-! Turn local two-sided ball comparisons into an exact identity of
finite measures. The centers need only lie on a set carrying the measures.
The set of centers does not have to be measurable. -/
open MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact

private theorem flux_weight_real {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {a : ℝ} (ha : 0 ≤ a) (E : Set Y) :
    (a.toNNReal • ν).real E = a * ν.real E := by
  rw [measureReal_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ ha]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ σ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure σ] {S : Set X}

/-- Only the left measure must be concentrated on the permitted centers.
A comparison at all sufficiently small closed balls extends to every set,
with the same nonnegative weights on both sides. -/
theorem weighted_measureReal_le_of_closedBall (hμ : ∀ᵐ x ∂μ, x ∈ S)
    {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hloc : ∀ p ∈ S, ∀ t : ℝ, 0 < t → t < ρ →
      a * μ.real (closedBall p t) ≤ b * σ.real (closedBall p t))
    (E : Set X) : a * μ.real E ≤ b * σ.real E := by
  let ν := a.toNNReal • μ
  let τ := b.toNNReal • σ
  have hball : ∀ p ∈ S, ∀ t ∈ Ioo (0:ℝ) ρ, ν (closedBall p t) ≤ τ (closedBall p t) := by
    intro p hp t ht
    apply (ENNReal.toReal_le_toReal (measure_ne_top ν _) (measure_ne_top τ _)).mp
    change ν.real _ ≤ τ.real _
    rw [flux_weight_real μ ha, flux_weight_real σ hb]
    exact hloc p hp t ht.1 ht.2
  have hcover : ν (E ∩ S) ≤ τ E := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have he : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hε.ne'
    obtain ⟨T, r, ht, hT, hr, hcov, hsum⟩ :=
      Besicovitch.exists_closedBall_covering_tsum_measure_le τ he
        (fun _ => Ioo 0 ρ) (E ∩ S) (by
          intro x _ δ hδ
          obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hρ hδ)
          exact ⟨t,⟨ht,(lt_min_iff.mp ht').1⟩,⟨ht,(lt_min_iff.mp ht').2⟩⟩)
    calc
      ν (E ∩ S) ≤ ν (⋃ p ∈ T, closedBall p (r p)) := measure_mono hcov
      _ ≤ ∑' p : T, ν (closedBall p.val (r p.val)) :=
        measure_biUnion_le ν ht (fun p => closedBall p (r p))
      _ ≤ ∑' p : T, τ (closedBall p.val (r p.val)) :=
        ENNReal.tsum_le_tsum fun p => hball p.val (hT p.property).2 _ (hr p.val p.property)
      _ ≤ τ (E ∩ S) + ↑ε := hsum
      _ ≤ τ E + ↑ε := add_le_add_left (measure_mono inter_subset_left) _
  have hES : E =ᵐ[μ] E ∩ S := hμ.mono fun _ hx =>
    propext ⟨fun h => ⟨h,hx⟩, fun h => h.1⟩
  have h : ν.real (E ∩ S) ≤ τ.real E :=
    (ENNReal.toReal_le_toReal (measure_ne_top ν _) (measure_ne_top τ _)).mpr hcover
  rw [flux_weight_real μ ha, flux_weight_real σ hb, ← measureReal_congr hES] at h
  exact h

/-- The admissible upper radius can depend on η. No single positive radius
needs to work for the entire family. The exponent d can be zero. -/
theorem flux_eq_smul_of_closedBall {c : ℝ} {d : ℕ}
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hσ : ∀ᵐ x ∂σ, x ∈ S) (hc : 0 < c)
    (hlocal : ∀ η : ℝ, 0 < η → η < 1 → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ p ∈ S, ∀ t : ℝ, 0 < t → t < ρ →
        c * (1-η)^d * μ.real (closedBall p t) ≤ σ.real (closedBall p t) ∧
        (1-η) * σ.real (closedBall p t) ≤ c * μ.real (closedBall p t)) :
    σ = (Real.toNNReal c) • μ := by
  apply Measure.ext
  intro E _
  have hglobal : ∀ᶠ η : ℝ in 𝓝[>] 0,
      c * (1-η)^d * μ.real E ≤ σ.real E ∧ (1-η) * σ.real E ≤ c * μ.real E := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with η hη
    obtain ⟨ρ,hρ,hl⟩ := hlocal η hη.1 hη.2
    have hpos := sub_nonneg.mpr hη.2.le
    constructor
    · have h := weighted_measureReal_le_of_closedBall (σ := σ) hμ
        (mul_nonneg hc.le (pow_nonneg hpos d)) zero_le_one hρ
        (fun p hp t ht ht' => by rw [one_mul]; exact (hl p hp t ht ht').1) E
      rwa [one_mul] at h
    · exact weighted_measureReal_le_of_closedBall hσ hpos hc.le hρ
        (fun p hp t ht ht' => (hl p hp t ht ht').2) E
  have ht : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 : Tendsto (fun η : ℝ => 1-η) (𝓝[>] 0) (𝓝 1) := by
    simpa using ht.const_sub 1
  have hle : c * μ.real E ≤ σ.real E := by
    simpa using le_of_tendsto (((h1.pow d).const_mul c).mul_const (μ.real E))
      (hglobal.mono fun _ h => h.1)
  have hge : σ.real E ≤ c * μ.real E := by
    simpa using le_of_tendsto (h1.mul_const (σ.real E)) (hglobal.mono fun _ h => h.2)
  have heq : σ.real E = (c.toNNReal • μ).real E := by
    rw [flux_weight_real μ hc.le]
    exact le_antisymm hge hle
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ _)
    (measure_ne_top (c.toNNReal • μ) _)).mp heq

end Crossing.Contact
end