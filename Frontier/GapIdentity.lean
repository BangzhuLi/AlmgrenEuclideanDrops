module

public import Frontier.ConvexTranslate
public import Frontier.CoerciveMoment
public import Frontier.BregmanIntegral
public import Frontier.MaxCoupling
public import Frontier.GlobalBregman

@[expose] public section

/-! The shape gap as a supremum of linear comparisons, and its exact
relation to the Bregman energy remainder for unbounded competitors. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {π : Measure (Model.X n × Model.X n)}

private theorem gap_self_integrable (hg : ConvexOn ℝ univ g) (hk : IsCompact K) :
    IntegrableOn (fun x => inner ℝ (gradient g x) x) K := by
  obtain ⟨L,_,hL⟩ := convex_gradient_bounded_on_compact hg hk
  have hm : Measurable (fun x => inner ℝ (gradient g x) x) :=
    (show Continuous (fun z : Model.X n × Model.X n => inner ℝ z.1 z.2)
      from continuous_fst.inner continuous_snd).measurable.comp
        ((Crossing.Alex.gradient_measurable g).prodMk measurable_id)
  have hi : IntegrableOn id K := continuous_id.continuousOn.integrableOn_compact hk
  apply (hi.norm.const_mul L).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hL x hx) (norm_nonneg _))

/-- The correlation scores of every feasible plan are absolutely bounded
by one constant depending only on the source, the potential and the target's
first moment. No potential integrability on the target is needed. -/
theorem coupling_correlation_bound (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : MeasurableSet E) (hi : IntegrableOn id E) :
    ∃ B : ℝ, ∀ π, Model.coupling K E π →
      Integrable (fun z => inner ℝ (gradient g z.1) z.2) π ∧
      |∫ z, inner ℝ (gradient g z.1) z.2 ∂π| ≤ B := by
  obtain ⟨L,_,hL⟩ := convex_gradient_bounded_on_compact hg hk
  have hm : Measurable (fun z : Model.X n × Model.X n => inner ℝ (gradient g z.1) z.2) :=
    (show Continuous (fun z : Model.X n × Model.X n => inner ℝ z.1 z.2)
      from continuous_fst.inner continuous_snd).measurable.comp
        (((Crossing.Alex.gradient_measurable g).comp measurable_fst).prodMk measurable_snd)
  refine ⟨∫ y in E, L * ‖y‖, ?_⟩
  intro ρ hρ
  obtain ⟨hj, hj'⟩ := lift_marginal_integral (g := fun y => L * ‖y‖)
    measurable_snd hρ.2.2 (hi.norm.const_mul L)
  have hd : ∀ᵐ z ∂ρ, ‖inner ℝ (gradient g z.1) z.2‖ ≤ L * ‖z.2‖ := by
    filter_upwards [coupling_ae_product hk.measurableSet he hρ] with z hz
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hL _ hz.1) (norm_nonneg _))
  refine ⟨hj.mono' hm.aestronglyMeasurable hd, ?_⟩
  rw [← Real.norm_eq_abs, ← hj']
  exact norm_integral_le_of_norm_le hj hd

/-- The linear integral for any feasible plan equals its correlation minus
the source self-pairing. -/
theorem coupling_linear_identity (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : MeasurableSet E) (hi : IntegrableOn id E) (hπ : Model.coupling K E π) :
    Integrable (Model.linearCost g) π ∧
    (∫ z, Model.linearCost g z ∂π) =
      (∫ z, inner ℝ (gradient g z.1) z.2 ∂π) - ∫ x in K, inner ℝ (gradient g x) x := by
  obtain ⟨_,hb⟩ := coupling_correlation_bound hg hk he hi
  obtain ⟨hj,hj'⟩ := lift_marginal_integral measurable_fst hπ.2.1
    (gap_self_integrable hg hk)
  have hs : Model.linearCost g = fun z =>
      inner ℝ (gradient g z.1) z.2 - inner ℝ (gradient g z.1) z.1 :=
    funext fun z => inner_sub_right _ _ _
  rw [hs, integral_sub (hb π hπ).1 hj, hj']
  exact ⟨(hb π hπ).1.sub hj, rfl⟩

/-- On a compact set the diagonal coupling maximizes the correlation.
The convex potential may be nonsmooth and need not be coercive. -/
theorem correlation_self_eq (hg : ConvexOn ℝ univ g) (hk : IsCompact K) :
    Model.correlation g K K = ∫ x in K, inner ℝ (gradient g x) x := by
  let D : Model.X n → Model.X n × Model.X n := fun x => (x,x)
  have hd : Measurable D := measurable_id.prodMk measurable_id
  let ρ := (volume.restrict K).map D
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hρ : Model.coupling K K ρ := by
    refine ⟨by unfold ρ; infer_instance, ?_, ?_⟩
    · unfold ρ
      rw [Measure.map_map measurable_fst hd]
      exact Measure.map_id
    · unfold ρ
      rw [Measure.map_map measurable_snd hd]
      exact Measure.map_id
  have hi : IntegrableOn id K := continuous_id.continuousOn.integrableOn_compact hk
  obtain ⟨B, hb⟩ := coupling_correlation_bound hg hk hk.measurableSet hi
  have hj : IntegrableOn g K := hg.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk
  unfold Model.correlation
  refine le_antisymm (csSup_le ⟨_,ρ,hρ,rfl⟩ ?_) (le_csSup ?_ ⟨ρ,hρ,?_⟩)
  · rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨hl,heq⟩ := coupling_linear_identity hg hk hk.measurableSet hi hσ
    obtain ⟨_,heq'⟩ := integral_bregmanCost hσ hj hj hl
    have hh := integral_nonneg_of_ae (coupling_bregman_nonneg hg hσ)
    linarith only [heq,heq',hh]
  · refine ⟨B,?_⟩
    rintro _ ⟨σ,hσ,rfl⟩
    exact (le_abs_self _).trans (hb σ hσ).2
  · exact (integral_map hd.aemeasurable (hb ρ hρ).1.1).symm

/-- Characterization of the gap by testing *all* couplings, already at
finite first moment. Existence of a maximizing plan is not required. -/
theorem gap_le_iff_forall_couplings (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : MeasurableSet E) (hvol : volume E = volume K) (hi : IntegrableOn id E) {c : ℝ} :
    Model.gap g K E ≤ c ↔ ∀ π, Model.coupling K E π →
      (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        (∫ z, Model.linearCost g z ∂π) ≤ c := by
  obtain ⟨ρ,hρ⟩ := coupling_of_equal_volume hk hvol
  obtain ⟨B,hB⟩ := coupling_correlation_bound hg hk he hi
  unfold Model.gap
  rw [correlation_self_eq hg hk]
  constructor
  · intro h σ hσ
    have hle : (∫ z, inner ℝ (gradient g z.1) z.2 ∂σ) ≤ Model.correlation g K E := by
      unfold Model.correlation
      refine le_csSup ⟨B,?_⟩ ⟨σ,hσ,rfl⟩
      rintro _ ⟨τ,hτ,rfl⟩
      exact (le_abs_self _).trans (hB τ hτ).2
    rw [(coupling_linear_identity hg hk he hi hσ).2]
    linarith only [h,hle]
  · intro h
    rw [sub_le_iff_le_add, add_comm, ← le_sub_iff_add_le]
    unfold Model.correlation
    refine csSup_le ⟨_,ρ,hρ,rfl⟩ ?_
    rintro _ ⟨σ,hσ,rfl⟩
    have ht := h σ hσ
    rw [(coupling_linear_identity hg hk he hi hσ).2] at ht
    linarith only [ht]

/-- Without boundedness of the competitor, finite energy gives a finite
Bregman infimum and the exact real-valued energy budget. -/
theorem bregman_remainder_eq_gap (hg : Model.potential g) (hk : IsCompact K)
    (hE : MeasurableSet E) (hvol : volume E = volume K) (hj : IntegrableOn g E) :
    Model.bregman g K E ≠ ⊤ ∧
    (Model.perimeter E).toReal + (∫ y in E, g y) -
      ((Model.perimeter K).toReal + (∫ x in K, g x)) -
      (Model.bregman g K E).toReal = Model.gap g K E := by
  have hi := integrableOn_id_of_potential hg (hvol.trans_ne hk.measure_ne_top) hj
  have hK : IntegrableOn g K :=
    hg.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk
  have plan (σ) (hσ : Model.coupling K E σ) :=
    integral_bregmanCost hσ hK hj (coupling_linear_identity hg.1 hk hE hi hσ).1
  have bound (σ) (hσ : Model.coupling K E σ) :
      Model.bregman g K E ≤ ENNReal.ofReal (∫ z, bregmanCost g z ∂σ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (plan σ hσ).1
      (coupling_bregman_nonneg hg.1 hσ)]
    exact iInf₂_le σ hσ
  obtain ⟨ρ,hρ⟩ := coupling_of_equal_volume hk hvol
  have hb := (lt_of_le_of_lt (bound ρ hρ) ENNReal.ofReal_lt_top).ne
  refine ⟨hb, le_antisymm ?_ ?_⟩
  · let d := (Model.perimeter E).toReal + (∫ y in E, g y) -
      ((Model.perimeter K).toReal + (∫ x in K, g x)) - Model.gap g K E
    have hd : ENNReal.ofReal d ≤ Model.bregman g K E := by
      refine le_iInf fun σ => le_iInf fun hσ => ?_
      change ENNReal.ofReal d ≤ ∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂σ
      rw [← ofReal_integral_eq_lintegral_ofReal (plan σ hσ).1
        (coupling_bregman_nonneg hg.1 hσ), (plan σ hσ).2]
      have hl := (gap_le_iff_forall_couplings hg.1 hk hE hvol hi).mp le_rfl σ hσ
      apply ENNReal.ofReal_le_ofReal
      unfold d
      linarith only [hl]
    have hreal := ENNReal.toReal_mono hb hd
    rw [ENNReal.toReal_ofReal'] at hreal
    have hx : d ≤ (Model.bregman g K E).toReal := (le_max_left _ _).trans hreal
    unfold d at hx
    linarith only [hx]
  · apply (gap_le_iff_forall_couplings hg.1 hk hE hvol hi).mpr
    intro σ hσ
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound σ hσ)
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (coupling_bregman_nonneg hg.1 hσ)),
      (plan σ hσ).2] at hreal
    linarith only [hreal]

/-- Exact shape-gap identity. No stationarity or regularity of the source
boundary, strict convexity, or extremal coupling is assumed. -/
theorem energy_gap_identity (hg : Model.potential g) (hk : IsCompact K)
    (hfK : Model.finitePerimeter K) (he : Model.finitePerimeter E)
    (hvol : volume E = volume K) (hfin : Model.energy g E < ⊤) :
    Model.energy g K + (Model.bregman g K E : EReal) + (Model.gap g K E : EReal) =
      Model.energy g E := by
  have hv := hvol.trans_ne hk.measure_ne_top
  have hj := (energy_lt_top_iff_integrableOn he hv hg).mp hfin
  obtain ⟨hb,h⟩ := bregman_remainder_eq_gap hg hk he.1 hvol hj
  rw [energy_eq_real_bounded hfK hk.isBounded hg, energy_eq_real he hv (potential_bddBelow hg) hj,
    ← EReal.coe_ennreal_toReal hb, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  linarith only [h]

/-- Finite-energy competitors: the strengthened comparison is equivalent
to the shape-gap bound, with the very same coefficient. -/
theorem energy_asymmetry_iff_gap (hg : Model.potential g) (hk : IsCompact K)
    (hfK : Model.finitePerimeter K) (he : Model.finitePerimeter E)
    (hvol : volume E = volume K) (hfin : Model.energy g E < ⊤) {c : ℝ} :
    Model.energy g K + (Model.bregman g K E : EReal) +
      ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E ↔
      c * (Model.asymmetry K E)^2 ≤ Model.gap g K E := by
  have hj := (energy_lt_top_iff_integrableOn he (hvol.trans_ne hk.measure_ne_top) hg).mp hfin
  have hb := (bregman_remainder_eq_gap hg hk he.1 hvol hj).1
  rw [← energy_gap_identity hg hk hfK he hvol hfin,
    energy_eq_real_bounded hfK hk.isBounded hg, ← EReal.coe_ennreal_toReal hb,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, add_le_add_iff_left]

/-- The infinite-energy branch requires no cancellation of extended values. -/
theorem energy_asymmetry_of_top {c : ℝ} (h : Model.energy g E = ⊤) :
    Model.energy g K + (Model.bregman g K E : EReal) +
      ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E := by
  rw [h]
  exact le_top

/-- The gap is nonnegative at every convex-class minimizing body, for
every admissible finite-energy competitor, bounded or unbounded. -/
theorem convex_min_gap_nonneg {v : ℝ} (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤) :
    0 ≤ Model.gap g K E := by
  have hfK := (convex_min_global hn hv hg hm).1.2.1
  have h := energy_asymmetry_iff_gap hg hm.1.1 hfK he.2.1 (he.2.2.trans hm.2.1.symm)
    hfin (c := 0)
  rw [zero_mul, EReal.coe_zero, add_zero] at h
  exact h.mp (convex_min_bregman hn hv hg hm he)

end Crossing.Contact
end
