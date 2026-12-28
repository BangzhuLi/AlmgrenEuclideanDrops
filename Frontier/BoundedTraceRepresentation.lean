import Frontier.TraceSupport

/-! Representation for a positive functional on bounded continuous
traces, with mass determined by compactly supported tests. -/
open Set Filter MeasureTheory Topology
open scoped Topology CompactlySupported ENNReal
noncomputable section
namespace Crossing.Contact
variable {Y D : Type*} [TopologicalSpace Y] [T35Space Y] [SigmaCompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [AddCommGroup D] [Module ℝ D]

/-- Tightness is derived from the variational characterization of total
mass. In particular the representing measure acts on *all* traces, not
just those vanishing at infinity. -/
theorem bounded_trace_representation (T : D →ₗ[ℝ] (Y → ℝ)) (J : D →ₗ[ℝ] ℝ)
    (hc : ∀ v, Continuous (T v)) (hb : ∀ v, ∃ b : ℝ, ∀ y, |T v y| ≤ b)
    (u : D) (hu : ∀ y, T u y = 1)
    (hp : ∀ v, (∀ y, 0 < T v y) → 0 ≤ J v)
    (hs : ∀ b : ℝ, 0 ≤ b →
      (∀ v, HasCompactSupport (T v) → (∀ y, T v y ≤ 1) → J v ≤ b) → J u ≤ b) :
    ∃ σ : Measure Y, IsFiniteMeasure σ ∧ ∀ v, J v = ∫ y, T v y ∂σ := by
  obtain ⟨A,hA⟩ := bounded_trace_lift T hc hb
  let : MeasurableSpace (StoneCech Y) := borel _
  let : BorelSpace (StoneCech Y) := ⟨rfl⟩
  let i := stoneCechUnit (α := Y)
  have hi : Continuous i := continuous_stoneCechUnit
  have hd : DenseRange i := denseRange_stoneCechUnit
  have hm : MeasurableSet (range i) := by
    obtain ⟨K,hK,heq⟩ := isSigmaCompact_range hi
    rw [← heq]
    exact MeasurableSet.iUnion fun j => (hK j).measurableSet
  have emb : MeasurableEmbedding i := isEmbedding_stoneCechUnit.measurableEmbedding hm
  have hu' (z) : A u z = 1 := by
    refine hd.induction_on (p := fun t => A u t = 1) z
      (isClosed_eq (A u).continuous continuous_const) ?_
    exact fun y => (hA u y).trans (hu y)
  have pos (v : D) (h : ∀ z, 0 < A v z) : 0 ≤ J v :=
    hp v fun y => (h (i y)).trans_eq (hA v y)
  obtain ⟨μ,hμ,he⟩ := trace_representation A J ⟨u,hu'⟩ pos
  have h₀ : J u = μ.real univ := by
    rw [he]
    simp only [hu',integral_const,smul_eq_mul,mul_one]
  have hr : J u ≤ μ.real (range i) := by
    refine hs _ measureReal_nonneg ?_
    intro v hv h₁
    have heq : (A v) ∘ i = T v := funext (hA v)
    rw [← heq] at hv h₁
    have hj := trace_indicator_le hi hd (g := A v) (A v).continuous hv h₁
    rw [he,← integral_indicator_one hm]
    exact integral_mono ((A v).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((integrable_const (1:ℝ)).indicator hm) hj
  have hfull : μ.restrict (range i) = μ := by
    rw [h₀,Measure.real,Measure.real] at hr
    have hle := (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp hr
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact (measure_compl hm (measure_ne_top μ _)).trans (tsub_eq_zero_of_le hle)
  refine ⟨μ.comap i,⟨by rw [emb.comap_apply]; exact measure_lt_top _ _⟩,?_⟩
  intro v
  have hmap := (emb.map_comap μ).trans hfull
  calc
    J v = ∫ z, A v z ∂μ := he v
    _ = ∫ z, A v z ∂(μ.comap i).map i := by rw [hmap]
    _ = ∫ y, T v y ∂μ.comap i := by
      rw [emb.integral_map]
      exact integral_congr_ae (Eventually.of_forall (hA v))

end Crossing.Contact
end
