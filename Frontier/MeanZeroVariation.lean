module

public import Frontier.ConcaveVariation
public import Frontier.PositiveSkin

@[expose] public section

/-! The centered normal speed used in R40 §2. No pressure identity is
assumed. The energy derivative of the raw hull, feasibility of the
volume repair and the negligible cost of that repair remain inputs. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

/-- Transfer centering from the test function to the density. -/
theorem integral_mul_center_eq_center_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {k φ : α → ℝ} (hk : Integrable k μ) (hφ : Integrable φ μ)
    (hp : Integrable (fun x => k x * φ x) μ) :
    (∫ x, k x * (φ x - ⨍ y, φ y ∂μ) ∂μ) =
      ∫ x, (k x - ⨍ y, k y ∂μ) * φ x ∂μ := by
  simp only [mul_sub, sub_mul]
  rw [integral_sub hp (hk.mul_const _), integral_sub hp (hφ.const_mul _),
    integral_mul_const, integral_const_mul, average_eq, average_eq, smul_eq_mul, smul_eq_mul]
  ring

/-- Compact support controls all products needed for the centered test.
    The measure may be the unnormalized surface measure. -/
theorem concave_tests_of_mean_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (hS : IsCompact S)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) {k : X → ℝ} (hk : Integrable k μ)
    (hzero : ∀ ψ : X → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ → (∫ x, ψ x ∂μ) = 0 →
      0 ≤ ∫ x, k x * ψ x ∂μ) :
    ∀ φ : X → ℝ, Continuous φ → ConcaveOn ℝ univ φ →
      0 ≤ ∫ x, (k x - ⨍ y, k y ∂μ) * φ x ∂μ := by
  intro φ hφ hc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hφ.continuousOn
  have hb : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M := hμ.mono fun x hx => hM x hx
  have hφi := Integrable.of_bound hφ.aestronglyMeasurable M hb
  rw [← integral_mul_center_eq_center_mul hk hφi (hk.mul_bdd hφ.aestronglyMeasurable hb)]
  exact hzero _ (hφ.sub continuous_const) (hc.sub (convexOn_const _ convex_univ))
    (integral_sub_average μ φ)

variable {n : ℕ} {K : Set (Model.X n)} {r v : ℝ} {g : Model.X n → ℝ}

/-- Surface integrability is a consequence of the bounded trace limit. -/
theorem integrable_trace_limit (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ frontier K) {H : Model.X n → ℝ}
    (hH : ∀ᵐ x ∂μ, Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ)) (𝓝 (H x))) :
    Integrable H μ := by
  have hm := aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
    (f := signedTrace K) (fun s => (continuous_signedTrace hn hk s).aestronglyMeasurable) hH
  apply Integrable.of_bound hm ((n : ℝ) / r)
  filter_upwards [hμ, hH] with x hx ht
  apply le_of_tendsto ht.norm
  refine Eventually.of_forall fun s => ?_
  have hb := signedTrace_bound hn hk hr hs hx s
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

/-- An inequality on just zero-mean speeds forces the Euler equation
    with the surface average of H+g as its actual constant. -/
theorem prescribed_of_mean_zero_tests (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ frontier K) {H : Model.X n → ℝ}
    (hg : Continuous g) (hgc : ConvexOn ℝ univ g)
    (hH : ∀ᵐ x ∂μ, Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ)) (𝓝 (H x)))
    (hzero : ∀ ψ : Model.X n → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ → (∫ x, ψ x ∂μ) = 0 →
      0 ≤ ∫ x, (H x + g x) * ψ x ∂μ) :
    ∀ᵐ x ∂μ, H x + g x = ⨍ y, H y + g y ∂μ := by
  have hK : ∀ᵐ x ∂μ, x ∈ K := hμ.mono fun _ hx => hk.1.isClosed.frontier_subset hx
  obtain ⟨M, hM⟩ := hk.1.exists_bound_of_continuousOn hg.continuousOn
  have hgi := Integrable.of_bound hg.aestronglyMeasurable M (hK.mono fun x hx => hM x hx)
  have hi : Integrable (fun x => H x + g x) μ :=
    (integrable_trace_limit hn hk hr hs hμ hH).add hgi
  exact prescribed_of_concave_tests hn hk hr hs hμ hg hgc hH
    (concave_tests_of_mean_zero hk.1 hK hi hzero)

/-- The pressure is fixed by the raw first variation, not a free input. -/
def surfacePressure (K : Set (Model.X n)) (g : Model.X n → ℝ) : ℝ :=
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  ⨍ x, signedMean K x + g x ∂μ

/-- The average used for the pressure has a strictly positive finite denominator. -/
theorem surfacePressure_eq_ratio (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (g : Model.X n → ℝ) :
    let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
    0 < μ.real univ ∧ μ univ < ⊤ ∧
      surfacePressure K g = (∫ x, signedMean K x + g x ∂μ) / μ.real univ := by
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  have ht : μ univ < ⊤ := by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact rolling_surface_finite hn hk hr hs
  have hp : 0 < μ univ := by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact rolling_surface_pos hn hk hr hs
  refine ⟨ENNReal.toReal_pos hp.ne' ht.ne, ht, ?_⟩
  unfold surfacePressure
  dsimp only
  rw [average_eq, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Only continuous globally concave normal speeds with zero boundary
    integral are tested. F represents the actual finite raw energy for
    small positive times. The normalization a may depend on the speed.
    The final limit is the energy cost of the volume repair divided by t. -/
def MeanZeroFirstVariation (K : Set (Model.X n)) (g : Model.X n → ℝ) (v : ℝ) : Prop :=
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  ∀ ψ : Model.X n → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ → (∫ x, ψ x ∂μ) = 0 →
    let U := normalVariation K ψ
    let R := restoredVariation K v ψ
    ∃ (a : ℝ) (F : ℝ → ℝ), 0 < a ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), Model.energy g (U t) = (F t : EReal) ∧
        Model.body (R t) ∧ volume (R t) = ENNReal.ofReal v ∧ Model.energy g (R t) < ⊤) ∧
      Tendsto (fun t => (F t - (Model.energy g K).toReal) / t)
        (𝓝[>] (0:ℝ)) (𝓝 (a * ∫ x, (signedMean K x + g x) * ψ x ∂μ)) ∧
      Tendsto (fun t => ((Model.energy g (R t)).toReal - (Model.energy g (U t)).toReal) / t)
        (𝓝[>] (0:ℝ)) (𝓝 0)

/-- Split the one-sided quotient at the energy of the unrestored body.
    Minimality is used on the volume-restored body only. -/
theorem mean_zero_tests_of_variation (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hvary : MeanZeroFirstVariation K g v) :
    let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
    ∀ ψ : Model.X n → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ → (∫ x, ψ x ∂μ) = 0 →
      0 ≤ ∫ x, (signedMean K x + g x) * ψ x ∂μ := by
  intro μ ψ hc hψ hz
  obtain ⟨a, F, ha, he, hraw, herr⟩ := hvary ψ hc hψ hz
  have hb : Model.energy g K ≠ ⊥ := by
    rw [(convex_min_properties hn hv hg hm).2.2.2]
    exact EReal.coe_ne_bot _
  have hsum := herr.add hraw
  rw [zero_add] at hsum
  apply nonneg_of_mul_nonneg_right _ ha
  apply ge_of_tendsto hsum
  filter_upwards [he, self_mem_nhdsWithin] with t ht hpos
  have ht' := hm.2.2 _ ht.2.1 ht.2.2.1
  have hle := EReal.toReal_le_toReal ht' hb ht.2.2.2.ne
  simp only [ht.1, EReal.toReal_coe, ← add_div, sub_add_sub_cancel]
  exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt (show 0 < t from hpos))

/-- Conditional R40 §2 conclusion with a prescribed pressure. Neither
    a perimeter first variation nor the negligible cost is proved here. -/
theorem convex_min_prescribed_of_mean_zero_variation (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hvary : MeanZeroFirstVariation K g v) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K),
      signedMean K x + g x = surfacePressure K g := by
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  obtain ⟨r, hr, hs, _, _, _, hH⟩ := convex_min_regular hn hv hg hm
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (rolling_surface_finite hn hm.1 hr hs).ne
  have hμ : ∀ᵐ x ∂μ, x ∈ frontier K := ae_restrict_mem isClosed_frontier.measurableSet
  exact prescribed_of_mean_zero_tests hn hm.1 hr hs hμ
    (continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)) hg.1 hH
    (mean_zero_tests_of_variation hn hv hg hm hvary)


end Crossing.Contact
end
