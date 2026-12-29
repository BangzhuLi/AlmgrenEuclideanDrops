module

public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-! Existence of a maximizing transport plan. Keeping probabilities on the
ambient product space avoids any extension or identification of measures
on the subtypes K and E. -/

open Set MeasureTheory
noncomputable section
namespace LiMath.Measure.Plans

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {ν σ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {K E : Set X} {f : X × X → ℝ}

/-- The two marginals are fixed in the weak topology. -/
def plans (ν σ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] :
    Set (ProbabilityMeasure (X × X)) :=
  {π | π.map Prod.fst = ν.toProbabilityMeasure ∧ π.map Prod.snd = σ.toProbabilityMeasure}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem mem_plans_iff {π : ProbabilityMeasure (X × X)} :
    π ∈ plans ν σ ↔ (π : Measure (X × X)).map Prod.fst = ν ∧
      (π : Measure (X × X)).map Prod.snd = σ := by
  exact ⟨fun h => ⟨congrArg ProbabilityMeasure.toMeasure h.1,
    congrArg ProbabilityMeasure.toMeasure h.2⟩,
    fun h => ⟨ProbabilityMeasure.toMeasure_injective h.1,
      ProbabilityMeasure.toMeasure_injective h.2⟩⟩

/-- Prokhorov compactness requires only tightness of the two individual marginals. -/
theorem isCompact_plans (ν σ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] :
    IsCompact (plans ν σ) := by
  have hc : IsClosed (plans ν σ) := by
    have h1 : IsClosed {π : ProbabilityMeasure (X × X) | π.map Prod.fst = ν.toProbabilityMeasure} :=
      isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
    have h2 : IsClosed {π : ProbabilityMeasure (X × X) | π.map Prod.snd = σ.toProbabilityMeasure} :=
      isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const
    exact h1.inter h2
  have ht : IsTightMeasureSet
      {((π : ProbabilityMeasure (X × X)) : Measure (X × X)) | π ∈ plans ν σ} := by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ := ν)).subset
      rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
      exact (mem_plans_iff.mp hπ).1
    · apply (isTightMeasureSet_singleton (μ := σ)).subset
      rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
      exact (mem_plans_iff.mp hπ).2
  have h := isCompact_closure_of_isTightMeasureSet (S := plans ν σ) ht
  rwa [hc.closure_eq] at h

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem plans_nonempty (ν σ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] :
    (plans ν σ).Nonempty := by
  refine ⟨(ν.prod σ).toProbabilityMeasure, mem_plans_iff.mpr ?_⟩
  change (ν.prod σ).map Prod.fst = ν ∧ (ν.prod σ).map Prod.snd = σ
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

/-- For an everywhere bounded continuous objective one can drop the
compact-support hypothesis completely. -/
theorem exists_max_plan_bounded (ν σ : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure σ] (hf : Continuous f) (hb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧
      π.map Prod.snd = σ ∧ ∀ ρ : Measure (X × X), IsProbabilityMeasure ρ →
      ρ.map Prod.fst = ν → ρ.map Prod.snd = σ →
      (∫ z, f z ∂ρ) ≤ ∫ z, f z ∂π := by
  obtain ⟨C, hC⟩ := hb
  let I : ProbabilityMeasure (X × X) → ℝ := fun π => ∫ z, f z ∂(π : Measure (X × X))
  have hi : Continuous I := by
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)
  obtain ⟨π, hp, hm⟩ := (isCompact_plans ν σ).exists_isMaxOn (plans_nonempty ν σ) hi.continuousOn
  obtain ⟨hfst, hsnd⟩ := mem_plans_iff.mp hp
  refine ⟨π.toMeasure, inferInstance, hfst, hsnd, ?_⟩
  intro ρ hρ hρ₁ hρ₂
  have hr : ρ.toProbabilityMeasure ∈ plans ν σ := mem_plans_iff.mpr ⟨hρ₁, hρ₂⟩
  exact hm hr

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] in
/-- Almost sure containment in the product follows from the marginal identities. -/
theorem plan_ae_mem (hν : ∀ᵐ x ∂ν, x ∈ K) (hσ : ∀ᵐ y ∂σ, y ∈ E)
    {ρ : Measure (X × X)} (h₁ : ρ.map Prod.fst = ν) (h₂ : ρ.map Prod.snd = σ) :
    ∀ᵐ z ∂ρ, z ∈ K ×ˢ E := by
  have hx : ∀ᵐ x ∂ρ.map Prod.fst, x ∈ K := by rwa [h₁]
  have hy : ∀ᵐ y ∂ρ.map Prod.snd, y ∈ E := by rwa [h₂]
  exact (ae_of_ae_map measurable_fst.aemeasurable hx).and
    (ae_of_ae_map measurable_snd.aemeasurable hy)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] in
/-- In particular the unrestricted continuous objective is integrable
for each plan in the compactly supported case. -/
theorem plan_integrable
    (hk : IsCompact K) (he : IsCompact E)
    (hν : ∀ᵐ x ∂ν, x ∈ K) (hσ : ∀ᵐ y ∂σ, y ∈ E) (hf : Continuous f)
    {ρ : Measure (X × X)} [IsProbabilityMeasure ρ]
    (h₁ : ρ.map Prod.fst = ν) (h₂ : ρ.map Prod.snd = σ) : Integrable f ρ := by
  obtain ⟨C, hC⟩ := (hk.prod he).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [plan_ae_mem hν hσ h₁ h₂] with z hz
  exact hC z hz

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] in
/-- A single bounded continuous truncation works for all the plans. -/
theorem bounded_plan_objective
    (hk : IsCompact K) (he : IsCompact E)
    (hν : ∀ᵐ x ∂ν, x ∈ K) (hσ : ∀ᵐ y ∂σ, y ∈ E) (hf : Continuous f) :
    ∃ g : X × X → ℝ, Continuous g ∧ (∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) ∧
      EqOn f g (K ×ˢ E) ∧ ∀ ρ : Measure (X × X), ρ.map Prod.fst = ν → ρ.map Prod.snd = σ →
      (∫ z, f z ∂ρ) = ∫ z, g z ∂ρ := by
  obtain ⟨C, hC⟩ := (hk.prod he).exists_bound_of_continuousOn hf.continuousOn
  let g : X × X → ℝ := fun z => max (-|C|) (min |C| (f z))
  have hg : Continuous g := continuous_const.max (continuous_const.min hf)
  have hb : ∀ z, ‖g z‖ ≤ |C| := by
    intro z
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg C)) (min_le_left _ _)⟩
  have hfg : EqOn f g (K ×ˢ E) := by
    intro z hz
    have h : ‖f z‖ ≤ |C| := (hC z hz).trans (le_abs_self C)
    rw [Real.norm_eq_abs, abs_le] at h
    change f z = max (-|C|) (min |C| (f z))
    rw [min_eq_right h.2, max_eq_right h.1]
  refine ⟨g, hg, ⟨|C|, hb⟩, hfg, ?_⟩
  intro ρ h₁ h₂
  exact integral_congr_ae ((plan_ae_mem hν hσ h₁ h₂).mono (fun _ hz => hfg hz))

/-- The scalar product is covered without a global boundedness hypothesis.
A single bounded continuous truncation agrees with the objective on every plan. -/
theorem exists_max_plan_compact
    (hk : IsCompact K) (he : IsCompact E)
    (hν : ∀ᵐ x ∂ν, x ∈ K) (hσ : ∀ᵐ y ∂σ, y ∈ E) (hf : Continuous f) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧
      π.map Prod.snd = σ ∧ ∀ ρ : Measure (X × X), IsProbabilityMeasure ρ →
      ρ.map Prod.fst = ν → ρ.map Prod.snd = σ →
      (∫ z, f z ∂ρ) ≤ ∫ z, f z ∂π := by
  obtain ⟨g, hg, hb, _, hi⟩ := bounded_plan_objective hk he hν hσ hf
  obtain ⟨π, hπ, h₁, h₂, hm⟩ := exists_max_plan_bounded ν σ hg hb
  refine ⟨π, hπ, h₁, h₂, ?_⟩
  intro ρ hρ hρ₁ hρ₂
  rw [hi ρ hρ₁ hρ₂, hi π h₁ h₂]
  exact hm ρ hρ hρ₁ hρ₂

end LiMath.Measure.Plans
end

open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace LiMath.Measure.Plans

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A bounded continuous objective maximized by a probability plan cannot
increase under replacement of any dominated finite subplan by another
finite measure with the same two marginals. The domination constant
need not be at most one. -/
theorem exchange_le {π A B : Measure (X × X)}
    [IsProbabilityMeasure π] [IsFiniteMeasure A] [IsFiniteMeasure B]
    {f : X × X → ℝ} (hf : Continuous f) (hb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C)
    (hopt : ∀ ρ : Measure (X × X), IsProbabilityMeasure ρ →
      ρ.map Prod.fst = π.map Prod.fst → ρ.map Prod.snd = π.map Prod.snd →
      (∫ z, f z ∂ρ) ≤ ∫ z, f z ∂π)
    {c : ℝ≥0} (hd : A ≤ c • π) (hfst : A.map Prod.fst = B.map Prod.fst)
    (hsnd : A.map Prod.snd = B.map Prod.snd) :
    (∫ z, f z ∂B) ≤ ∫ z, f z ∂A := by
  let t : ℝ≥0 := (c + 1)⁻¹
  have hc : 0 < c + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (inv_pos.mpr hc)
  have hle : A ≤ (c + 1) • π := by
    rw [add_smul, one_smul]
    exact hd.trans (Measure.le_add_right le_rfl)
  have hpart : t • A ≤ π := by
    calc
      t • A ≤ t • ((c + 1) • π) := by
        intro s
        rw [Measure.smul_apply, Measure.smul_apply]
        exact mul_le_mul_of_nonneg_left (hle s) (show (0 : ℝ≥0∞) ≤ t from zero_le)
      _ = π := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  let D := π - t • A
  let ρ := D + t • B
  have hdec : D + t • A = π := Measure.sub_add_cancel_of_le hpart
  have hmap (g : X × X → X) (hg : Measurable g) (hab : A.map g = B.map g) :
      ρ.map g = π.map g := by
    calc
      ρ.map g = (D + t • A).map g := by
        unfold ρ
        rw [Measure.map_add _ _ hg, Measure.map_add _ _ hg,
          Measure.map_smul t hg.aemeasurable, Measure.map_smul t hg.aemeasurable, hab]
      _ = π.map g := congrArg (Measure.map g) hdec
  have h₁ := hmap Prod.fst measurable_fst hfst
  have h₂ := hmap Prod.snd measurable_snd hsnd
  have hprob : IsProbabilityMeasure ρ := by
    constructor
    have heq := congrArg (fun ν : Measure X => ν univ) h₁
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ, measure_univ] using heq
  obtain ⟨C, hC⟩ := hb
  have hi (ν : Measure (X × X)) [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all ν hC)
  have hval : (∫ z, f z ∂(D + t • B)) ≤ ∫ z, f z ∂(D + t • A) :=
    (hopt ρ hprob h₁ h₂).trans_eq (congrArg (fun ν => ∫ z, f z ∂ν) hdec.symm)
  rw [integral_add_measure (hi D) (hi _), integral_add_measure (hi D) (hi _),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hval
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hval) ht

end LiMath.Measure.Plans
