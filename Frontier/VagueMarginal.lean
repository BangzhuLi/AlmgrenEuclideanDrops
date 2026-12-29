module

public import Frontier.VagueCompactness
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-! First marginal of a vague displacement limit. Escape of mass is
allowed in either coordinate. A compact cutoff on the product permits
comparison with a test supported in any prescribed open source set. -/

variable {ι : Type*} {l : Filter ι}

set_option maxHeartbeats 420000 in
omit [NormedSpace ℝ X] in
/-- The first marginal of a vague graph limit cannot exceed the
vague source limit. No tightness of the displacement is assumed. -/
theorem displacement_vague_fst_le [l.NeBot]
    {α : ι → Measure X} {T : ι → X → X} {ρ : Measure (X × X)} {η : Measure X}
    [∀ j, IsFiniteMeasure (α j)] [IsFiniteMeasure ρ] [IsFiniteMeasure η]
    (ha : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ x, f x ∂α j) l (𝓝 (∫ x, f x ∂η)))
    (hj : ∀ G : X × X → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x, G (x,T j x - x) ∂α j) l (𝓝 (∫ z, G z ∂ρ))) :
    ρ.fst ≤ η := by
  refine Measure.le_iff.mpr ?_
  intro B hB
  rw [fst_apply hB, (measurable_fst hB).measure_eq_iSup_isCompact ρ,
      B.measure_eq_iInf_isOpen η]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk =>
    le_iInf fun U => le_iInf fun hU => le_iInf fun hu => ?_
  have hkU : Prod.fst '' K ⊆ U := image_subset_iff.mpr (hK.trans (preimage_mono hU))
  obtain ⟨f,hf,hf0,hfc,hf'⟩ := exists_continuous_one_zero_of_isCompact
    (hk.image continuous_fst) hu.isClosed_compl (disjoint_compl_right_iff_subset.mpr hkU)
  obtain ⟨ψ,hψ,_,hψc,hψ'⟩ :=
    exists_continuous_one_zero_of_isCompact hk isClosed_empty (by simp)
  let G := fun z : X × X => ψ z * f z.1
  have hG : Continuous G := ψ.continuous.mul (f.continuous.comp continuous_fst)
  have hGc : HasCompactSupport G := hψc.mul_right (f' := fun z => f z.1)
  have h₁ : ρ.real K ≤ ∫ z, G z ∂ρ := by
    rw [← integral_indicator_one hk.measurableSet]
    refine integral_mono ?_ (hG.integrable_of_hasCompactSupport hGc) ?_
    · exact (integrable_const (μ := ρ) (1:ℝ)).indicator hk.measurableSet
    · refine indicator_le' ?_ (fun z _ => mul_nonneg (hψ' z).1 (hf' z.1).1)
      intro z hz
      have hψz : ψ z = 1 := hψ hz
      have hfz : f z.1 = 1 := hf (mem_image_of_mem _ hz)
      simp [G,hψz,hfz]
  have h₂ : (∫ z, G z ∂ρ) ≤ ∫ x, f x ∂η := by
    refine le_of_tendsto_of_tendsto (hj G hG hGc) (ha f f.continuous hfc)
      (Eventually.of_forall ?_)
    intro j
    change (∫ x, G (x,T j x - x) ∂α j) ≤ ∫ x, f x ∂α j
    by_cases hi : Integrable (fun x => G (x,T j x - x)) (α j)
    · refine integral_mono hi (f.continuous.integrable_of_hasCompactSupport hfc) ?_
      intro x
      exact mul_le_of_le_one_left (hf' x).1 (hψ' (x,T j x-x)).2
    · rw [integral_undef hi]
      exact integral_nonneg fun x => (hf' x).1
  have h₃ : (∫ x, f x ∂η) ≤ η.real U := by
    rw [← integral_indicator_one hu.measurableSet]
    refine integral_mono (f.continuous.integrable_of_hasCompactSupport hfc)
      ((integrable_const (μ := η) (1:ℝ)).indicator hu.measurableSet) ?_
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hf' x).2
    · rw [indicator_of_notMem hx]
      exact (hf0 hx).le
  exact (ENNReal.toReal_le_toReal (measure_ne_top ρ _) (measure_ne_top η _)).mp
    (h₁.trans (h₂.trans h₃))

/-- Extract a vague joint graph limit and prove marginal domination
in a single subsequence, assuming only vague source convergence, a
uniform mass bound, and a.e. measurable transports. -/
theorem exists_displacement_vague_subseq_fst_le (α : ℕ → Measure X) (T : ℕ → X → X)
    {η : Measure X} [IsFiniteMeasure η]
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hm : ∀ j, α j univ ≤ M)
    (ht : ∀ j, AEMeasurable (T j) (α j))
    (ha : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ x, f x ∂α j) atTop (𝓝 (∫ x, f x ∂η))) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (X × X)), StrictMono φ ∧ IsFiniteMeasure ρ ∧
      ρ univ ≤ M ∧ ρ.fst ≤ η ∧
      ∀ G : X × X → ℝ, Continuous G → HasCompactSupport G →
        Tendsto (fun j => ∫ x, G (x,T (φ j) x - x) ∂α (φ j)) atTop
          (𝓝 (∫ z, G z ∂ρ)) := by
  obtain ⟨φ,ρ,hφ,hρ,hb,hj⟩ := exists_displacement_vague_subseq α T hM hm ht
  refine ⟨φ,ρ,hφ,hρ,hb,?_,hj⟩
  have hfin (j) : IsFiniteMeasure ((α ∘ φ) j) := ⟨(hm _).trans_lt hM.lt_top⟩
  exact displacement_vague_fst_le (α := α ∘ φ) (T := T ∘ φ)
    (fun f hc hs => (ha f hc hs).comp hφ.tendsto_atTop) hj


end Crossing.Contact
end
