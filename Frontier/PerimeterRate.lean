module

public import Frontier.HullRate

@[expose] public section

/-! Isolate the remaining, purely perimeter, first variation on zero-mean
directions. No differentiability in t of the boundary is assumed. -/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {c v : ℝ}

/-- Remaining geometric obligation, with the same area scale as in the
volume variation. This predicate is not asserted here. -/
def CenteredPerimeterRate (K : Set (Model.X n)) (c : ℝ) : Prop :=
  let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
  ∀ ψ : Model.X n → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ → (∫ x, ψ x ∂μ) = 0 →
    Tendsto (fun t => ((Model.perimeter (normalVariation K ψ t)).toReal -
        (Model.perimeter K).toReal) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ x, signedMean K x * ψ x ∂μ))

theorem raw_variation_of_perimeter (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : areaScale n c) (hp : CenteredPerimeterRate K c) :
    RawMeanZeroFirstVariation K g v := by
  obtain ⟨r,hr,hs,_,_,_,hH⟩ := convex_min_regular hn hv hg hm
  unfold RawMeanZeroFirstVariation
  intro μ ψ hψ hconc hz
  refine ⟨c,hc.1,?_,?_⟩
  · have hvol := normalVariation_volume hn hc hm.1 hr hs hψ hconc
    dsimp only at hvol
    have he : volume.real K = v := by
      rw [Measure.real_def,hm.2.1,ENNReal.toReal_ofReal hv.le]
    rw [he,hz,mul_zero] at hvol
    exact hvol
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (rolling_surface_finite hn hm.1 hr hs).ne
  have hμ : ∀ᵐ x ∂μ, x ∈ frontier K := ae_restrict_mem isClosed_frontier.measurableSet
  have hi : IntegrableOn (signedMean K) (frontier K) (hausdorffMeasure ((n-1:ℕ):ℝ)) :=
    integrable_trace_limit hn hm.1 hr hs hμ hH
  have hcompact := hm.1.1.of_isClosed_subset isClosed_frontier hm.1.1.isClosed.frontier_subset
  have ha : Integrable (fun x => signedMean K x * ψ x) μ :=
    hi.mul_continuousOn hψ.continuousOn hcompact
  have hb : Integrable (fun x => g x * ψ x) μ := by
    have hc' : IntegrableOn (fun x => g x * ψ x) (frontier K) μ :=
      (hg.1.locallyLipschitz.continuous.mul hψ).continuousOn.integrableOn_compact hcompact
    unfold IntegrableOn μ at hc'
    rw [Measure.restrict_restrict isClosed_frontier.measurableSet,inter_self] at hc'
    exact hc'
  have hsum : (∫ x, (signedMean K x + g x) * ψ x ∂μ) =
      (∫ x, signedMean K x * ψ x ∂μ) + ∫ x, ψ x * g x ∂μ := by
    simp_rw [add_mul]
    rw [integral_add ha hb]
    simp_rw [mul_comm (g _)]
  rw [hsum,mul_add]
  have hw := normalVariation_integral hn hc hm.1 hr hs hψ hconc hg.1.locallyLipschitz
  refine ((hp ψ hψ hconc hz).add hw).congr' ?_
  have hE := normalVariation_eventually_body hn hm.1 hr hs hψ.continuousOn
  filter_upwards [hE.filter_mono nhdsWithin_le_nhds] with t ht
  rw [energy_eq_real_bounded ⟨ht.1.measurableSet,body_perimeter_lt_top ht⟩ ht.1.isBounded hg,
    energy_eq_real_bounded ⟨hm.1.1.measurableSet,body_perimeter_lt_top hm.1⟩ hm.1.1.isBounded hg,
    EReal.toReal_coe,EReal.toReal_coe]
  ring

/-- Conditional Euler equation. The common area factor exists without any
variation hypothesis, but the asserted perimeter limit is still needed. -/
theorem convex_min_prescribed_of_perimeter (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (h : ∃ c, areaScale n c ∧ CenteredPerimeterRate K c) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      signedMean K x + g x = surfacePressure K g := by
  obtain ⟨c,hc,hp⟩ := h
  exact convex_min_prescribed_of_raw_variation hn hv hg hm
    (raw_variation_of_perimeter hn hv hg hm hc hp)

end Crossing.Contact
end
