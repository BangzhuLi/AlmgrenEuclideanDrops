module

public import Frontier.StressProduct
public import Frontier.MollSequence

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {K : Set X} {F Z ξ : X → X} {f g : X → ℝ} {C L : ℝ≥0} {s Q l : ℝ}

/-- A continuous cost has convergent integrals along uniformly convergent
continuous fields on a compact domain. The limiting field need only be
defined correctly on the domain. -/
theorem integral_cost_uniform {Y : ℕ → X → X} {e : ℕ → ℝ} {P : X × X → ℝ}
    (hk : IsCompact K) (hP : Continuous P) (hξ : ContinuousOn ξ K)
    (hy : ∀ n, Continuous (Y n)) (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ n x, x ∈ K → dist (Y n x) (ξ x) ≤ e n) :
    Tendsto (fun n => ∫ x in K, P (x,Y n x) ∂μ) atTop
      (𝓝 (∫ x in K, P (x,ξ x) ∂μ)) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hξ
  obtain ⟨D,hD⟩ := he.bddAbove_range
  have ht : ∀ᵐ x ∂μ.restrict K, Tendsto (fun n => (x,Y n x)) atTop (𝓝 (x,ξ x)) := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    refine tendsto_const_nhds.prodMk_nhds (tendsto_iff_dist_tendsto_zero.mpr ?_)
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hd n x hx) he
  have hb (n : ℕ) : ∀ᵐ x ∂μ.restrict K, (x,Y n x) ∈ K ×ˢ Metric.closedBall 0 (D + B) := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    refine ⟨hx,Metric.mem_closedBall.mpr ?_⟩
    exact (dist_triangle _ (ξ x) _).trans
      (add_le_add ((hd n x hx).trans (hD (mem_range_self n))) (by simpa using hB x hx))
  exact (compact_observable_limit hk (hk.prod (isCompact_closedBall _ _)) hP
    (fun n => (continuous_id.prodMk (hy n)).measurable) hb ht).2

/-- Extend an estimate on smooth tests to Lipschitz tests, for an arbitrary
control set S ⊆ K. The approximation cost disappears, including the factor
incurred when extending to the ambient space. -/
theorem stress_limit {S : Set X} {B A : ℝ}
    (hk : IsCompact K) (hb : μ (frontier K) = 0) (hs : S ⊆ K)
    (hz : ∃ C : ℝ≥0, LipschitzOnWith C Z K) (hf : Continuous f) (hg : ContDiff ℝ 2 g)
    (h : ∀ (Y : X → X) (T : ℝ), ContDiff ℝ 2 Y → (∀ x ∈ S, ‖Y x‖ ≤ T) →
      |(∫ x in K, pairing Z Y f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (Y x) ∂μ| ≤
        B * (A * T))
    (hl : LipschitzOnWith L ξ K) (hq : ∀ x ∈ S, ‖ξ x‖ ≤ Q) :
    IntegrableOn (pairing Z ξ f s) K μ ∧
    |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
      B * (A * Q) := by
  obtain ⟨Y,e,D,he,hy,hd,hu,ht⟩ := smooth_lip_sequence hk.measurableSet hb hl
  obtain ⟨C,hz'⟩ := hz
  obtain ⟨hi,hp⟩ := pairing_integral_limit hk hb hz' hf s hd ht
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  have hc : Continuous (fun z : X × X => inner ℝ (gradient g z.1) z.2) := by
    simp only [inner_gradient_left]
    exact (hg'.continuous.comp continuous_fst).clm_apply continuous_snd
  have hq' := integral_cost_uniform (μ := μ) hk hc hl.continuousOn
    (fun n => (hy n).continuous) he hu
  have hb' : Tendsto (fun n => B * (A * (Q + e n))) atTop (𝓝 (B * (A * Q))) := by
    simpa only [add_zero] using ((he.const_add Q).const_mul A).const_mul B
  refine ⟨hi,le_of_tendsto_of_tendsto (hp.sub hq').abs hb' (Eventually.of_forall ?_)⟩
  intro n
  apply h (Y n) _ (hy n)
  intro x hx
  rw [add_comm, ← dist_zero_right]
  exact (dist_triangle _ (ξ x) _).trans (add_le_add (hu n x (hs hx)) (by simpa using hq x hx))

variable {N : X → X} {β : X → ℝ} {δ C₀ D M A : ℝ} {σ : Measure X}

/-- Lipschitz test version with a bound solely on the boundary. -/
theorem stress_integral_lipschitz_test (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hn : NormalData K (fun x => l - g x) N)
    (hN : ContDiff ℝ 2 N) (ht : TraceControl K N Z β δ C₀ D) (hC : 0 ≤ C₀) (hD : 0 ≤ D)
    (hσ : σ (skin K) < ∞) (hgauss : GaussLaw K N μ σ) (hs : |s| ≤ A * δ^2)
    (hm : ∀ x ∈ skin K, |l - g x| ≤ M) (hq : ∀ x ∈ skin K, ‖ξ x‖ ≤ Q)
    (hξ : LipschitzOnWith L ξ K) (hg : ContDiff ℝ 2 g)
    (hz : ∃ J : ℝ≥0, LipschitzOnWith J Z K) :
    let f := fun x => l - g x
    IntegrableOn (pairing Z ξ f s) K μ ∧
    |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
      (σ (skin K)).toReal * ((D+C₀*M+A) * δ^2 * Q) := by
  intro f
  refine stress_limit hk (hc.addHaar_frontier μ) (fun _ hx => (hn.outer hx).1) hz
    (continuous_const.sub hg.continuous) hg ?_ hξ hq
  intro Y T hY hT
  exact (stress_integral_smooth_test hk hc hi hn hN ht hC hD hσ hgauss hs hm hT hY hg hz).2

end Crossing.Contact
end
