module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-! Sequential compactness for vague convergence of measures on
proper real normed spaces. Embed the space into its open unit ball.
Prokhorov gives a weakly convergent subsequence on the closed ball,
and every compact test extends by zero across the boundary. -/

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] in
private theorem compact_test_extension {e : X → X} (he : IsOpenEmbedding e)
    {g : X → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) :
    ∃ f : BoundedContinuousFunction X ℝ, (∀ x, f (e x) = g x) ∧ ∀ y ∉ range e, f y = 0 := by
  let f := Function.extend e g (fun _ => 0)
  have h₁ : ∀ x, f (e x) = g x := he.injective.extend_apply _ _
  have h₂ : ∀ y ∉ range e, f y = 0 := fun y hy => Function.extend_apply' g _ y hy
  have hK := hs.isCompact.image he.continuous
  have h₃ (y) (hy : y ∉ e '' tsupport g) : f y = 0 := by
    by_cases h : y ∈ range e
    · obtain ⟨x,rfl⟩ := h
      rw [h₁]
      exact (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy ⟨x,h,rfl⟩)).eq_of_nhds
    · exact h₂ y h
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr ?_
    intro y
    by_cases hy : y ∈ e '' tsupport g
    · obtain ⟨x,_,rfl⟩ := hy
      apply he.continuousAt_iff.mp
      rw [show f ∘ e = g from funext h₁]
      exact hc.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact (h₃ z hz).symm
  obtain ⟨C,hC⟩ := (HasCompactSupport.intro hK h₃).exists_bound_of_continuous cf
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨f,cf⟩ (C+C) ?_,h₁,h₂⟩
  intro x y
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hC x) (hC y))

/-- Probability measures on a proper real normed space have a vaguely
convergent subsequence. The limit is a subprobability: any mass at the
boundary of the compactification is discarded. -/
theorem exists_vague_probability_subseq (π : ℕ → ProbabilityMeasure X) :
    ∃ (φ : ℕ → ℕ) (ν : Measure X), StrictMono φ ∧ ν univ ≤ 1 ∧
      ∀ g : X → ℝ, Continuous g → HasCompactSupport g →
        Tendsto (fun j => ∫ x, g x ∂(π (φ j) : Measure X)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  let e : X → X := Subtype.val ∘ Homeomorph.unitBall
  have he : IsOpenEmbedding e := isOpen_ball.isOpenEmbedding_subtypeVal.comp
    Homeomorph.unitBall.isOpenEmbedding
  have hball (x) : e x ∈ closedBall (0 : X) 1 :=
    ball_subset_closedBall (Homeomorph.unitBall x).property
  let σ := fun j => (π j).map e
  have hs := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => closedBall (0 : X) 1)
    tendsto_const_nhds (fun _ => isCompact_closedBall _ _) (Or.inl inferInstance)
  have hm (j) : ∀ _n : ℕ, σ j (closedBall (0 : X) 1)ᶜ ≤ 0 := by
    intro _
    have hz : e ⁻¹' (closedBall (0 : X) 1)ᶜ = ∅ := by
      ext x
      simp [hball x]
    unfold σ
    rw [ProbabilityMeasure.map_apply_of_aemeasurable _
      he.continuous.measurable.aemeasurable isClosed_closedBall.measurableSet.compl,hz]
    simp
  obtain ⟨ρ,_,φ,hφ,hl⟩ := hs.tendsto_subseq (x := σ) hm
  let ν := (ρ : Measure X).comap e
  have hν : ν univ ≤ 1 := by
    unfold ν
    rw [he.measurableEmbedding.comap_apply]
    exact (measure_mono (subset_univ _)).trans (by rw [measure_univ])
  refine ⟨φ,ν,hφ,hν,?_⟩
  intro g hc hgc
  obtain ⟨f,hf,hz⟩ := compact_test_extension he hc hgc
  have hi (j) : (∫ x, f x ∂(σ j : Measure X)) = ∫ x, g x ∂(π j : Measure X) := by
    unfold σ
    rw [ProbabilityMeasure.toMeasure_map,he.measurableEmbedding.integral_map]
    simp_rw [hf]
  have hi' : (∫ x, f x ∂(ρ : Measure X)) = ∫ x, g x ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← he.measurableEmbedding.map_comap,he.measurableEmbedding.integral_map]
    simp_rw [hf]
    rfl
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl f
  simp_rw [Function.comp_apply,hi,hi'] at h
  exact h

/-- Every sequence of nonnegative measures with a bounded mass has
a common subsequence converging against all continuous compact tests.
This includes zero masses. No tightness or moment bound is required. -/
theorem exists_vague_subseq_of_mass_le (π : ℕ → Measure X)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hm : ∀ j, π j univ ≤ M) :
    ∃ (φ : ℕ → ℕ) (ν : Measure X), StrictMono φ ∧ IsFiniteMeasure ν ∧ ν univ ≤ M ∧
      ∀ g : X → ℝ, Continuous g → HasCompactSupport g →
        Tendsto (fun j => ∫ x, g x ∂π (φ j)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  let σ : ℕ → FiniteMeasure X := fun j => ⟨π j,⟨(hm j).trans_lt hM.lt_top⟩⟩
  have hm' (j) : (σ j).mass ∈ Icc 0 M.toNNReal :=
    ⟨bot_le,ENNReal.toNNReal_mono hM (hm j)⟩
  obtain ⟨m,hmass,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => (σ j).mass) hm'
  obtain ⟨φ,ν,hφ,hν,hv⟩ := exists_vague_probability_subseq (fun j => (σ (ψ j)).normalize)
  have hle : (m • ν) univ ≤ M := by
    rw [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
    refine (mul_le_of_le_one_right zero_le hν).trans ?_
    exact (ENNReal.coe_le_coe.mpr hmass.2).trans_eq (ENNReal.coe_toNNReal hM)
  refine ⟨ψ ∘ φ,m • ν,hψ.comp hφ,⟨hle.trans_lt hM.lt_top⟩,hle,?_⟩
  intro g hc hs
  have hi (j) : (∫ x, g x ∂π j) = (σ j).mass •
      ∫ x, g x ∂((σ j).normalize : Measure X) := by
    have he := congrArg FiniteMeasure.toMeasure (σ j).self_eq_mass_smul_normalize
    rw [FiniteMeasure.toMeasure_smul] at he
    change (∫ x, g x ∂((σ j) : Measure X)) = _
    rw [he,integral_smul_nnreal_measure]
    rfl
  simp_rw [hi,integral_smul_nnreal_measure]
  exact (hlim.comp hφ.tendsto_atTop).smul (hv g hc hs)

/-- Vague compactness of joint source/displacement laws. Even
unbounded sources can be used if their masses are uniformly bounded. -/
theorem exists_displacement_vague_subseq (α : ℕ → Measure X) (T : ℕ → X → X)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hm : ∀ j, α j univ ≤ M)
    (ht : ∀ j, AEMeasurable (T j) (α j)) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (X × X)), StrictMono φ ∧ IsFiniteMeasure ρ ∧ ρ univ ≤ M ∧
      ∀ G : X × X → ℝ, Continuous G → HasCompactSupport G →
        Tendsto (fun j => ∫ x, G (x,T (φ j) x - x) ∂α (φ j)) atTop
          (𝓝 (∫ z, G z ∂ρ)) := by
  let Y := fun j x => (x,T j x - x)
  have hy (j) : AEMeasurable (Y j) (α j) :=
    aemeasurable_id.prodMk ((ht j).sub aemeasurable_id)
  have hb (j) : (α j).map (Y j) univ ≤ M := by
    rw [map_apply_of_aemeasurable (hy j) MeasurableSet.univ,preimage_univ]
    exact hm j
  obtain ⟨φ,ρ,hφ,hρ,hb',hl⟩ := exists_vague_subseq_of_mass_le
    (fun j => (α j).map (Y j)) hM hb
  refine ⟨φ,ρ,hφ,hρ,hb',?_⟩
  intro G hc hs
  have h := hl G hc hs
  simp_rw [integral_map (hy _) hc.aestronglyMeasurable] at h
  exact h


end Crossing.Contact
end
