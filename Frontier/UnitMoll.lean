module

public import Frontier.NormalExtension
public import Frontier.PerimeterTest
public import Frontier.SignedMean
public import Frontier.MollSequence

@[expose] public section

/-! Smooth normal calibration after mollifying a fixed Lipschitz extension.
Exact unit length holds on the entire prescribed collar at small scales.
The trace limit uses differentiability for surface measure. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact

/-- A fixed smooth map to the closed unit ball which agrees with radial
normalization outside the open ball of radius one half. -/
theorem exists_unit_retraction (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    ∃ H : X → X, ContDiff ℝ 2 H ∧ (∀ x, ‖H x‖ ≤ 1) ∧
      ∀ x, (1 : ℝ) / 2 ≤ ‖x‖ → H x = ‖x‖⁻¹ • x := by
  let S := {x : X | (1 : ℝ) / 2 ≤ ‖x‖}
  let N := fun x : X => ‖x‖⁻¹ • x
  have hc : IsClosed S := isClosed_le continuous_const continuous_norm
  have hn (x : X) (hx : x ∈ S) : 0 < ‖x‖ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx
  obtain ⟨J, hJ, he⟩ := smooth_extension_of_local (N := N) (k := 2) hc (by
    intro x hx
    refine ⟨N, ?_, Eventually.of_forall fun _ => rfl⟩
    have hx' := norm_pos_iff.mp (hn x hx)
    exact ((contDiffAt_id.norm ℝ hx').inv (hn x hx).ne').smul contDiffAt_id)
  refine ⟨fun x => (2 / (1 + ‖J x‖ ^ 2) : ℝ) • J x, ?_, ?_, ?_⟩
  · exact (contDiff_const.div (contDiff_const.add (hJ.norm_sq ℝ))
      (fun x => by positivity)).smul hJ
  · intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 / (1 + ‖J x‖ ^ 2)),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖J x‖ - 1)]
  · intro x hx
    have h1 : ‖J x‖ = 1 := by
      rw [he hx]
      dsimp only [N]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hn x hx).ne']
    dsimp only
    rw [h1, he hx]
    norm_num [N]

/-- Normalization at a point within half a unit of a unit vector costs
at most twice the approximation error. -/
theorem unit_retraction_error {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X → X} (heq : ∀ x, (1 : ℝ) / 2 ≤ ‖x‖ → H x = ‖x‖⁻¹ • x)
    {y u : X} {a : ℝ} (hu : ‖u‖ = 1) (hy : ‖y - u‖ ≤ a) (ha : a ≤ 1 / 2) :
    ‖H y‖ = 1 ∧ ‖H y - u‖ ≤ 2 * a := by
  have hd : |‖u‖ - ‖y‖| ≤ a := (abs_norm_sub_norm_le u y).trans (by rw [norm_sub_rev]; exact hy)
  rw [hu] at hd
  have hhalf : (1 : ℝ) / 2 ≤ ‖y‖ := by linarith [(abs_le.mp hd).2]
  have hny : ‖y‖ ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf).ne'
  constructor
  · rw [heq _ hhalf, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hny]
  · have he : ‖H y - y‖ = |1 - ‖y‖| := by
      rw [heq _ hhalf, show ‖y‖⁻¹ • y - y = (‖y‖⁻¹ - 1) • y by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      calc
        _ = |(‖y‖⁻¹ - 1) * ‖y‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        _ = _ := by rw [sub_mul, inv_mul_cancel₀ hny, one_mul]
    have htri := dist_triangle (H y) y u
    simp only [dist_eq_norm] at htri
    apply htri.trans
    rw [he, two_mul]
    exact add_le_add hd hy

/-- Composition with a fixed smooth map preserves convergence of traces
at every differentiability point of the original Lipschitz field. -/
theorem moll_trace_comp_tendsto {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {F H : X → X} {p : X → ℝ}
    {L : ℝ≥0} {x : X} (hF : LipschitzWith L F) (hd : DifferentiableAt ℝ F x)
    (hp : ContDiff ℝ 2 p) (hsp : Function.support p ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z ∂μ = 1) (hH : ContDiff ℝ 2 H) :
    Tendsto (fun h => traceDiv (H ∘ moll μ p F h) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (traceDiv (H ∘ F) x)) := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  let Q := fun z : X × (X →L[ℝ] X) => T ((fderiv ℝ H z.1).comp z.2)
  have hQ : ContDiff ℝ 1 Q := by
    have hd' : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right le_rfl
    exact T.contDiff.comp ((hd'.comp contDiff_fst).clm_comp contDiff_snd)
  have htrace (G : X → X) (hg : DifferentiableAt ℝ G x) :
      traceDiv (H ∘ G) x = Q (G x, fderiv ℝ G x) := by
    unfold traceDiv
    rw [fderiv_comp x (hH.differentiable (by norm_num) _) hg]
    rfl
  have hlim : Tendsto (fun h => moll μ p F h x) (𝓝[>] (0 : ℝ)) (𝓝 (F x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h0 : Tendsto (fun h : ℝ => (L : ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (L : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (moll_smooth hF hp hsp hpos hm hh).2.2 x
  have hdlim := moll_fderiv_tendsto hF hd hp hsp hpos hm
  rw [htrace F hd]
  refine ((hQ.continuous.tendsto _).comp (hlim.prodMk_nhds hdlim)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (htrace _ ((moll_smooth hF hp hsp hpos hm hh).1.differentiable (by norm_num) x)).symm

variable {n : ℕ} {K : Set (Model.X n)} {F H : Model.X n → Model.X n}
    {p : Model.X n → ℝ} {L : ℝ≥0} {r h : ℝ}

/-- Exact unit calibration on the whole collar, including the outer part
of a moving layer. The same radial map works for every scale. -/
theorem unit_moll (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hF : LipschitzWith L F)
    (he : ∀ x, -(r/2) < signedSupport K x → F x = gradient (signedSupport K) x)
    (hp : ContDiff ℝ 2 p) (hsp : Function.support p ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z = 1) (hH : ContDiff ℝ 2 H)
    (hbound : ∀ x, ‖H x‖ ≤ 1) (heq : ∀ x, (1 : ℝ) / 2 ≤ ‖x‖ → H x = ‖x‖⁻¹ • x)
    (hh : 0 < h) :
    let V := H ∘ moll volume p F h
    ContDiff ℝ 2 V ∧ (∀ x, ‖V x‖ ≤ 1) ∧
      ((L : ℝ) * h ≤ 1 / 2 → ∀ x, -(r/2) < signedSupport K x →
        ‖V x‖ = 1 ∧ ‖V x - gradient (signedSupport K) x‖ ≤ 2 * L * h) := by
  intro V
  obtain ⟨hY, _, hnear⟩ := moll_smooth hF hp hsp hpos hm hh
  refine ⟨hH.comp hY, fun _ => hbound _, ?_⟩
  intro ha x hx
  have h1 : ‖gradient (signedSupport K) x‖ = 1 := ((signed_collar hn hk hr hs).2.1 x hx).1
  have h := hnear x
  rw [he x hx, dist_eq_norm] at h
  rw [mul_assoc]
  exact unit_retraction_error heq h1 h ha

/-- The limit is for surface measure on the original body. The fixed
extension and its normalized composition both coincide locally with the
signed normal at each boundary point. -/
theorem unit_moll_trace_ae (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hF : LipschitzWith L F)
    (he : ∀ x, -(r/2) < signedSupport K x → F x = gradient (signedSupport K) x)
    (hp : ContDiff ℝ 2 p) (hsp : Function.support p ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z = 1) (hH : ContDiff ℝ 2 H)
    (heq : ∀ x, (1 : ℝ) / 2 ≤ ‖x‖ → H x = ‖x‖⁻¹ • x) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K),
      Tendsto (fun h => traceDiv (H ∘ moll volume p F h) x)
        (𝓝[>] (0 : ℝ)) (𝓝 (signedMean K x)) := by
  let N := gradient (signedSupport K)
  have ho : IsOpen {x | -(r/2) < signedSupport K x} :=
    isOpen_lt continuous_const (continuous_signedSupport hn hk)
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet,
    signedTrace_ae hn hk hr hs] with x hx hd
  have hmem : ∀ᶠ y in 𝓝 x, -(r/2) < signedSupport K y := ho.eventually_mem (by
    change -(r/2) < signedSupport K x
    rw [signedSupport_frontier hn hk hx]
    linarith)
  have he' : F =ᶠ[𝓝 x] N := hmem.mono fun y hy => he y hy
  have he'' : H ∘ F =ᶠ[𝓝 x] N := by
    filter_upwards [hmem, he'] with y hy hy'
    have h1 : ‖N y‖ = 1 := ((signed_collar hn hk hr hs).2.1 y hy).1
    rw [Function.comp_apply, hy', heq _ (by rw [h1]; norm_num), h1, inv_one, one_smul]
  have hf : DifferentiableAt ℝ F x := hd.1.congr_of_eventuallyEq he'
  have hlim := moll_trace_comp_tendsto hF hf hp hsp hpos hm hH
  have ht : traceDiv (H ∘ F) x = signedMean K x := by
    rw [signedMean, divField_eq_traceDiv, traceDiv, traceDiv, he''.fderiv_eq]
  rwa [ht] at hlim

end Crossing.Contact
end
