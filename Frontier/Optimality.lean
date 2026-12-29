module

public import Frontier.Existence

@[expose] public section

/-! Unnormalized squared cost. The comparison runs over all joint measures
with the indicated marginals, including measures not induced by maps. -/
open Set Filter MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.OT
open Crossing.Alex LiMath.Measure.Plans
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {ν σ : Measure X} {C R : ℝ≥0} {Φ : X → ℝ} {q : X → X}

def quadratic (z : X × X) : ℝ := ‖z.1 - z.2‖ ^ 2

def graphPlan (ν : Measure X) (T : X → X) := ν.map (fun x => (x,T x))

structure UniqueQuadratic (ν σ : Measure X) (π : Measure (X × X)) : Prop where
  first : π.map Prod.fst = ν
  second : π.map Prod.snd = σ
  finite_cost : Integrable quadratic π
  compare : ∀ ρ : Measure (X × X), ρ.map Prod.fst = ν → ρ.map Prod.snd = σ →
    Integrable quadratic ρ ∧ (∫ z, quadratic z ∂π) ≤ ∫ z, quadratic z ∂ρ ∧
      ((∫ z, quadratic z ∂ρ) ≤ ∫ z, quadratic z ∂π → ρ = π)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem dual_point (hc : ConvexOn ℝ univ Φ) {x a y : X}
    (ha : DifferentiableAt ℝ Φ a) (hx : DifferentiableAt ℝ Φ x)
    (hy : gradient Φ a = y) :
    let A : X → ℝ := fun v => ‖v‖ ^ 2 - 2 * Φ v
    A x - A a + quadratic (a,y) ≤ quadratic (x,y) ∧
      (A x - A a + quadratic (a,y) = quadratic (x,y) → gradient Φ x = y) := by
  have hs : IsSubgradientOn Φ univ a (gradient Φ a) :=
    ConvexProximal.gradient_subgradient hc ha.hasFDerivAt
  rw [hy] at hs
  have h := hs x (mem_univ _)
  rw [inner_sub_right, real_inner_comm x y, real_inner_comm a y] at h
  dsimp [quadratic]
  rw [norm_sub_sq_real, norm_sub_sq_real]
  refine ⟨by linarith only [h], fun he => gradient_eq_of_support hx ?_⟩
  intro v _
  have hv := hs v (mem_univ _)
  rw [inner_sub_right] at hv ⊢
  rw [real_inner_comm a y] at hv
  rw [real_inner_comm x y]
  linarith only [he, hv]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
private theorem lift_integral {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} {g : Z → X} {f : X → ℝ} (hg : Measurable g)
    (h : ρ.map g = ν) (hf : Integrable f ν) :
    Integrable (fun z => f (g z)) ρ ∧ (∫ z, f (g z) ∂ρ) = ∫ x, f x ∂ν := by
  subst ν
  exact ⟨(integrable_map_measure hf.1 hg.aemeasurable).mp hf,
    (integral_map hg.aemeasurable hf.1).symm⟩

/-- The measurable inverse supplies contacts at almost every target.
Equality in the integrated dual bound forces concentration on the graph. -/
theorem optimal_of_inverse [IsFiniteMeasure ν]
    (hc : ∀ᵐ x ∂ν, ‖x‖ ≤ C) (hr : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (hΦ : ConvexOn ℝ univ Φ) (hl : Continuous Φ)
    (hd : ∀ᵐ x ∂ν, DifferentiableAt ℝ Φ x)
    (hq : Measurable q) (ht : ν.map (gradient Φ) = σ) (hb : σ.map q = ν)
    (hinv : ∀ᵐ y ∂σ, gradient Φ (q y) = y) :
    UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) := by
  let t := fun x => (x,gradient Φ x)
  have hT : Measurable t := measurable_id.prodMk (gradient_measurable Φ)
  let π := ν.map t
  have h₁ : π.map Prod.fst = ν := by
    rw [show π = ν.map t from rfl, Measure.map_map measurable_fst hT]
    exact Measure.map_id
  have h₂ : π.map Prod.snd = σ := by
    rw [show π = ν.map t from rfl, Measure.map_map measurable_snd hT]
    exact ht
  have hkc : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : X) C := by simpa using hc
  have hkr : ∀ᵐ y ∂σ, y ∈ Metric.closedBall (0 : X) R := by simpa using hr
  have hi (ρ : Measure (X × X)) (hx : ρ.map Prod.fst = ν) (hy : ρ.map Prod.snd = σ) :
      Integrable quadratic ρ := by
    have : IsFiniteMeasure ρ := by
      have e := congrArg (fun m : Measure X => m univ) hx
      simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at e
      exact ⟨e.trans_lt (measure_lt_top _ _)⟩
    have hcont : Continuous (quadratic (X := X)) :=
      (continuous_fst.sub continuous_snd).norm.pow 2
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : X) C).prod
      (isCompact_closedBall (0 : X) R)).exists_bound_of_continuousOn hcont.continuousOn
    refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [plan_ae_mem hkc hkr hx hy] with z hz
    exact hM z hz
  have hπ := hi π h₁ h₂
  refine ⟨h₁, h₂, hπ, ?_⟩
  intro ρ hx hy
  have hρ := hi ρ hx hy
  let A : X → ℝ := fun x => ‖x‖ ^ 2 - 2 * Φ x
  have hA : Integrable A ν := by
    have hAc : Continuous A := (continuous_norm.pow 2).sub (continuous_const.mul hl)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X) C).exists_bound_of_continuousOn
      hAc.continuousOn
    exact (integrable_const M).mono' hAc.aestronglyMeasurable (hkc.mono fun x h => hM x h)
  let r : X × X → X := q ∘ Prod.snd
  have hm : Measurable r := hq.comp measurable_snd
  have he : ρ.map r = ν := by
    unfold r
    rw [← Measure.map_map hq measurable_snd, hy, hb]
  let g := fun z : X × X => (r z,z.2)
  have hi' : ∀ᵐ z ∂ρ, gradient Φ (r z) = z.2 := by
    rw [← hy] at hinv
    exact ae_of_ae_map measurable_snd.aemeasurable hinv
  have hg : ρ.map g = π := by
    calc
      ρ.map g = ρ.map (t ∘ r) := by
        apply Measure.map_congr
        filter_upwards [hi'] with z hz
        exact Prod.ext rfl hz.symm
      _ = π := by rw [← Measure.map_map hT hm, he]
  obtain ⟨i₁, e₁⟩ := lift_integral measurable_fst hx hA
  obtain ⟨i₂, e₂⟩ := lift_integral hm he hA
  obtain ⟨i₃, e₃⟩ := lift_integral (hm.prodMk measurable_snd) hg hπ
  let D : X × X → ℝ := fun z => A z.1 - A (r z) + quadratic (g z)
  have iD : Integrable D ρ := (i₁.sub i₂).add i₃
  have eqD : (∫ z, D z ∂ρ) = ∫ z, quadratic z ∂π := by
    refine (integral_add (i₁.sub i₂) i₃).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub i₁ i₂, e₁, e₂, e₃, sub_self, zero_add]
  have hx' := hd
  rw [← hx] at hx'
  rw [← he] at hd
  have hdual : ∀ᵐ z ∂ρ, D z ≤ quadratic z ∧
      (D z = quadratic z → gradient Φ z.1 = z.2) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hx',
      ae_of_ae_map hm.aemeasurable hd, hi'] with z dx dr h
    exact dual_point hΦ dr dx h
  have hle : D ≤ᵐ[ρ] quadratic := hdual.mono fun _ h => h.1
  have hlower := integral_mono_ae iD hρ hle
  refine ⟨hρ, eqD.ge.trans hlower, fun hrev => ?_⟩
  have heq := (integral_eq_iff_of_ae_le iD hρ hle).mp
    (le_antisymm hlower (hrev.trans eqD.ge))
  have hgraph : id =ᵐ[ρ] t ∘ Prod.fst := by
    filter_upwards [hdual, heq] with z hz hz'
    exact Prod.ext rfl (hz.2 hz').symm
  calc
    ρ = ρ.map id := Measure.map_id.symm
    _ = ρ.map (t ∘ Prod.fst) := Measure.map_congr hgraph
    _ = ν.map t := by rw [← Measure.map_map hT measurable_fst, hx]

/-- Both graph measures are the unique optimizers, for arbitrary common
positive finite mass and Haar-absolutely-continuous bounded marginals. -/
theorem bounded_optimal (μ : Measure X) [μ.IsAddHaarMeasure]
    [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hm : ν univ = σ univ) (hn : ν univ ≠ 0)
    (hc : ∀ᵐ x ∂ν, ‖x‖ ≤ C) (hr : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (ha : ν ≪ μ) (hb : σ ≪ μ) :
    ∃ Φ ψ : X → ℝ, ConvexOn ℝ univ Φ ∧ LipschitzWith R Φ ∧
      ConvexOn ℝ univ ψ ∧ LipschitzWith C ψ ∧
      ν.map (gradient Φ) = σ ∧ σ.map (gradient ψ) = ν ∧
      (∀ᵐ x ∂ν, gradient ψ (gradient Φ x) = x) ∧
      (∀ᵐ y ∂σ, gradient Φ (gradient ψ y) = y) ∧
      UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) ∧
      UniqueQuadratic σ ν (graphPlan σ (gradient ψ)) := by
  obtain ⟨Φ, ψ, hΦ, hL, hψ, hL', ht, hs, hx, hy⟩ :=
    bounded_gradients μ hm hn hc hr ha hb
  exact ⟨Φ, ψ, hΦ, hL, hψ, hL', ht, hs, hx, hy,
    optimal_of_inverse hc hr hΦ hL.continuous (differentiable_ac μ ha Φ hΦ)
      (gradient_measurable ψ) ht hs hy,
    optimal_of_inverse hr hc hψ hL'.continuous (differentiable_ac μ hb ψ hψ)
      (gradient_measurable Φ) hs ht hx⟩

end Crossing.OT

