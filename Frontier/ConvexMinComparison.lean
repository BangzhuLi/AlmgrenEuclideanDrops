module

public import Frontier.ApproxPlan
public import Frontier.SecantBridge
public import Frontier.PotLocal

@[expose] public section

/-! Bounded comparison under the actual variational hypothesis. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E : Set (Model.X n)}

/-- The source is any minimizer in the convex class. The potential is
finite, convex and coercive. No smoothness or stationarity is assumed.
The competing set is bounded, need not be convex, and carries its full
unnormalized volume. -/
theorem convex_min_bounded_comparison (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E) (hw : volume E = volume K) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨R,P,d,S,H,hK,hE,hd,hd0,hb,hvol,hsub,hP,hae,hH,hstat,herr⟩ :=
    convex_min_smooth_sequence hn hv hg hm he
  choose G hG hc hGg using fun j => smooth_local_potential hg R.coe_nonneg (hd j)
  choose π hπ _ hplan using fun j => bounded_approx_plan hn he hf
    (hw.trans (hvol j).symm) (hstat j (surfacePressure K g)) (hH j) (hsub j) hE
      (hP j) (hd j) (herr j) (hG j) (hc j) (hGg j)
  have hD := isCompact_closedBall (0 : Model.X n) (R:ℝ)
  have hs := fun j => (hb j).1.measurableSet
  obtain ⟨ν,l,hl',hl,ht⟩ := compact_varying_couplings hD he hf.1 hs hsub hπ
  have hν := coupling_moving_limit hD hm.1.1 he hs hsub hae hπ hl ht
  have hcont : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  have hsec (t : ℝ) (ht' : t ∈ Ioc (0:ℝ) 1) :
      (Model.perimeter K).toReal - (Model.perimeter E).toReal ≤
        ∫ z, secantCost g t z ∂ν.toMeasure := by
    let e := fun j => 8*P*(R:ℝ)*d j + 2*d j/t * (volume E).toReal
    have hlim : Tendsto e atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div, zero_mul, add_zero] using
        (hd0.const_mul (8*P*(R:ℝ))).add (((hd0.const_mul 2).div_const t).mul_const
          (volume E).toReal)
    refine varying_comparison hD hm.1.1 hK he hf.1 hb hsub hae hπ hν hl ht
      (continuous_secantCost hcont t) hlim ?_
    intro j
    have hh := integral_linearCost_le_secantCost hcont (hG j) (hc j) (hGg j)
      ht' (hsub j) hE (hπ j)
    unfold e
    linarith only [hplan j,hh]
  obtain ⟨hi,hcost⟩ := secantCost_to_linear hg hK hE hν hsec
  exact ⟨ν.toMeasure,hν,hi,by linarith only [hcost]⟩

end Crossing.Contact
end
