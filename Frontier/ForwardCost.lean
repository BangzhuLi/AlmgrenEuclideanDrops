module

public import Frontier.StressLipschitz

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {K : Set X} {F Z ξ : X → X} {f g : X → ℝ} {C L : ℝ≥0} {s Q l : ℝ}

/-- Costs pass to the limit without a common derivative bound. The
fields need not be measurable off K. -/
theorem forward_cost_limit {Y : ℕ → X → X} {y : X → X}
    (hk : IsCompact K) (hg : ContDiff ℝ 2 g)
    (hl : ∀ j, ∃ L : ℝ≥0, LipschitzOnWith L (Y j) K)
    (hb : ∀ j x, x ∈ K → ‖Y j x - x‖ ≤ Q)
    (ht : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j => Y j x) atTop (𝓝 (y x))) :
    IntegrableOn (fun x => inner ℝ (gradient g x) (y x - x)) K μ ∧
    Tendsto (fun j => ∫ x in K, inner ℝ (gradient g x) (Y j x - x) ∂μ)
      atTop (𝓝 (∫ x in K, inner ℝ (gradient g x) (y x - x) ∂μ)) := by
  choose L hL using hl
  choose V hv he using fun j => (hL j).extend_finite_dimension
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  have hp : Continuous (fun z : X × X => inner ℝ (gradient g z.1) z.2) := by
    simp only [inner_gradient_left]
    exact (hg'.continuous.comp continuous_fst).clm_apply continuous_snd
  let H := fun (j : ℕ) (x : X) => (x,V j x - x)
  have hm (j : ℕ) : Measurable (H j) :=
    (continuous_id.prodMk ((hv j).continuous.sub continuous_id)).measurable
  have hbd (j : ℕ) : ∀ᵐ x ∂μ.restrict K, H j x ∈ K ×ˢ Metric.closedBall 0 Q := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    refine ⟨hx,Metric.mem_closedBall.mpr ?_⟩
    simpa only [H, dist_zero_right, he j hx] using hb j x hx
  have ht' : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j => H j x) atTop (𝓝 (x,y x - x)) := by
    filter_upwards [ht,ae_restrict_mem hk.measurableSet] with x ht₁ hx
    have hv' : Tendsto (fun j => V j x) atTop (𝓝 (y x)) :=
      ht₁.congr' (Eventually.of_forall fun j => he j hx)
    exact tendsto_const_nhds.prodMk_nhds (hv'.sub tendsto_const_nhds)
  obtain ⟨hi,ht₂⟩ := compact_observable_limit hk (hk.prod (isCompact_closedBall _ _))
    hp hm hbd ht'
  refine ⟨hi,ht₂.congr' (Eventually.of_forall fun j => integral_congr_ae ?_)⟩
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  simp only [H,he j hx]

/-- The stress paired with a transport derivative, before subtracting the identity. -/
def forwardWork (Z : X → X) (f : X → ℝ) (s : ℝ) (x : X) (M : X →L[ℝ] X) : ℝ :=
  LinearMap.trace ℝ X (stressTensor Z f s x * M.toLinearMap)

omit [MeasurableSpace X] [BorelSpace X] in
theorem forwardWork_continuous (Z : X → X) (f : X → ℝ) (s : ℝ) (x : X) :
    Continuous (forwardWork Z f s x) := by
  have he : forwardWork Z f s x = fun M => stressProduct (f x + s) (fderiv ℝ Z x) M := by
    funext M
    unfold forwardWork stressTensor traceDiv stressProduct
    rw [sub_add_eq_add_sub]
  rw [he]
  exact (continuous_stressProduct X).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem forwardWork_split {Y : X → X} (hk : IsCompact K) (hc : Convex ℝ K)
    (hl : LipschitzOnWith L Y K) (Z : X → X) (f : X → ℝ) (s : ℝ) :
    (fun x => forwardWork Z f s x (fderiv ℝ Y x)) =ᵐ[μ.restrict K]
      (fun x => pairing Z (fun z => Y z - z) f s x + pairing Z id f s x) := by
  filter_upwards [ae_diff_of_null_frontier hk.measurableSet (hc.addHaar_frontier μ) hl] with x hx
  have he := (hx.hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv
  change fderiv ℝ (fun z => Y z - z) x = _ at he
  unfold pairing forwardWork
  rw [he,fderiv_id]
  change _ = LinearMap.trace ℝ X (stressTensor Z f s x *
    ((fderiv ℝ Y x).toLinearMap - (1 : Module.End ℝ X))) +
    LinearMap.trace ℝ X (stressTensor Z f s x * 1)
  rw [mul_sub,map_sub,sub_add_cancel]

end Crossing.Contact
end
