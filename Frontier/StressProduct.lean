module

public import Frontier.StressComparison

@[expose] public section


open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {K : Set X} {F Z ξ : X → X} {f g : X → ℝ} {C L : ℝ≥0} {s Q l : ℝ}

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
/-- The derivative is needed only in the interior. Values of the field
away from the set may be completely arbitrary. -/
theorem ae_norm_fderiv_on {Z : X → X}
    (hk : MeasurableSet K) (hb : μ (frontier K) = 0)
    (hz : LipschitzOnWith C Z K) :
    ∀ᵐ x ∂μ.restrict K, ‖fderiv ℝ Z x‖ ≤ C := by
  have hnf : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hb
  filter_upwards [ae_restrict_mem hk, ae_restrict_of_ae hnf] with x hx hn
  have hi : x ∈ interior K := by
    by_contra h
    exact hn ⟨subset_closure hx,h⟩
  exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hi) hz

/-- Evaluate the stress pairing on independent derivative variables.
The order of factors is the ordinary product, without a transpose. -/
def stressProduct (u : ℝ) (A B : X →L[ℝ] X) : ℝ :=
  LinearMap.trace ℝ X ((A.toLinearMap + (u - LinearMap.trace ℝ X A.toLinearMap) •
    (1 : Module.End ℝ X)) * B.toLinearMap)

theorem continuous_stressProduct (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    Continuous (fun p : ℝ × (X →L[ℝ] X) × (X →L[ℝ] X) =>
      stressProduct p.1 p.2.1 p.2.2) := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  change Continuous fun p : ℝ × (X →L[ℝ] X) × (X →L[ℝ] X) =>
    T ((p.2.1 + (p.1 - T p.2.1) • (1 : X →L[ℝ] X)).comp p.2.2)
  exact T.continuous.comp
    ((continuous_snd.fst.add
      ((continuous_fst.sub (T.continuous.comp continuous_snd.fst)).smul
        continuous_const)).clm_comp continuous_snd.snd)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem pairing_stressProduct (Z ξ : X → X) (f : X → ℝ) (s : ℝ) (x : X) :
    pairing Z ξ f s x = stressProduct (f x + s) (fderiv ℝ Z x) (fderiv ℝ ξ x) := by
  unfold pairing stressTensor traceDiv stressProduct
  rw [sub_add_eq_add_sub]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
/-- Bounded convergence for scalar observables whose varying arguments
remain in a fixed compact set. No regularity is required of the limit. -/
theorem compact_observable_limit {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U : Set E} {P : E → ℝ} {Y : ℕ → X → E} {y : X → E}
    (hk : IsCompact K) (hu : IsCompact U) (hp : Continuous P)
    (hm : ∀ n, Measurable (Y n)) (hb : ∀ n, ∀ᵐ x ∂μ.restrict K, Y n x ∈ U)
    (ht : ∀ᵐ x ∂μ.restrict K, Tendsto (fun n => Y n x) atTop (𝓝 (y x))) :
    IntegrableOn (fun x => P (y x)) K μ ∧
    Tendsto (fun n => ∫ x in K, P (Y n x) ∂μ) atTop (𝓝 (∫ x in K, P (y x) ∂μ)) := by
  obtain ⟨B,hB⟩ := hu.exists_bound_of_continuousOn hp.continuousOn
  have hbi : IntegrableOn (fun _ : X => B) K μ := integrableOn_const hk.measure_lt_top.ne
  have hme (n : ℕ) : AEStronglyMeasurable (fun x => P (Y n x)) (μ.restrict K) :=
    (hp.measurable.comp (hm n)).aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ x ∂μ.restrict K, ‖P (Y n x)‖ ≤ B :=
    (hb n).mono fun _ hx => hB _ hx
  have hlim : ∀ᵐ x ∂μ.restrict K, Tendsto (fun n => P (Y n x)) atTop (𝓝 (P (y x))) :=
    ht.mono fun _ hx => (hp.tendsto _).comp hx
  refine ⟨hbi.mono' (aestronglyMeasurable_of_tendsto_ae _ hme hlim) ?_,
    tendsto_integral_of_dominated_convergence (fun _ => B) hme hbi hbd hlim⟩
  filter_upwards [hlim,ae_all_iff.mpr hbd] with x hx hx'
  exact le_of_tendsto hx.norm (Eventually.of_forall hx')

/-- A.e. derivative convergence with a common Lipschitz bound passes
through the stress pairing even when Z is only Lipschitz on K. -/
theorem pairing_integral_limit {Y : ℕ → X → X}
    (hk : IsCompact K) (hb : μ (frontier K) = 0) (hz : LipschitzOnWith C Z K)
    (hf : Continuous f) (s : ℝ) (hy : ∀ n, LipschitzWith L (Y n))
    (hd : ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun n => fderiv ℝ (Y n) x) atTop (𝓝 (fderiv ℝ ξ x))) :
    IntegrableOn (pairing Z ξ f s) K μ ∧
    Tendsto (fun n => ∫ x in K, pairing Z (Y n) f s x ∂μ) atTop
      (𝓝 (∫ x in K, pairing Z ξ f s x ∂μ)) := by
  let P := fun p : ℝ × (X →L[ℝ] X) × (X →L[ℝ] X) => stressProduct p.1 p.2.1 p.2.2
  let G := fun (V : X → X) (x : X) => (f x + s, fderiv ℝ Z x, fderiv ℝ V x)
  let U := ((fun x => f x + s) '' K) ×ˢ
    (Metric.closedBall (0 : X →L[ℝ] X) C ×ˢ Metric.closedBall (0 : X →L[ℝ] X) L)
  have hu : IsCompact U := (hk.image (hf.add continuous_const)).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hm (n : ℕ) : Measurable (G (Y n)) :=
    (hf.add continuous_const).measurable.prodMk
      ((measurable_fderiv ℝ Z).prodMk (measurable_fderiv ℝ (Y n)))
  have hbd (n : ℕ) : ∀ᵐ x ∂μ.restrict K, G (Y n) x ∈ U := by
    filter_upwards [ae_restrict_mem hk.measurableSet,ae_norm_fderiv_on hk.measurableSet hb hz]
      with x hx hzx
    refine ⟨⟨x,hx,rfl⟩,?_,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hzx
    · simpa only [Metric.mem_closedBall,dist_zero_right] using
        norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hy n)
  have ht : ∀ᵐ x ∂μ.restrict K, Tendsto (fun n => G (Y n) x) atTop (𝓝 (G ξ x)) := by
    filter_upwards [hd] with x hx
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hx)
  have he (V : X → X) : pairing Z V f s = fun x => P (G V x) :=
    funext (pairing_stressProduct Z V f s)
  simp only [he]
  exact compact_observable_limit hk hu (continuous_stressProduct X) hm hbd ht

end Crossing.Contact
end
