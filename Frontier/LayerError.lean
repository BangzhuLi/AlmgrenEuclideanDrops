module

public import Frontier.UniformBalance
public import Frontier.LayerBand

@[expose] public section

/-! Quantitative signed layer formula. The same constants and small-time
threshold work for all fields with the indicated divergence controls. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

theorem signed_layer_error (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : LocallyLipschitz ψ) (a : ℝ) :
    let D := K + closedBall (0 : Model.X n) 1
    let d := signedSupport K
    let R := layerRegion D d ψ a
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ (f : Model.X n → ℝ) (W : Model.X n → Model.X n) (B : ℝ),
      Continuous f → LocallyLipschitz W → 0 ≤ B →
      (∀ x, -(r/2) < d x → inner ℝ (gradient d x) (W x) = f x) →
      (∀ x ∈ D, |traceDiv W x| ≤ B ∧ |traceDiv (fun y => ψ y • W y) x| ≤ B) →
      |((∫ x in R t, f x) - ∫ x in K, f x) -
        t * (∫ y in frontier K, ψ y * f y ∂σ)| ≤ M * B * t^2 := by
  intro D d R
  obtain ⟨hD,hsub,hroll,_⟩ := layer_ambient hk
  obtain ⟨τ,_,_,_,_,hG,_⟩ := signed_flux_measure hn hD zero_lt_one hroll
  obtain ⟨C,J,hC,hJ,hband⟩ := signed_layer_band hn hk hr hs hg hψ.continuous a
  refine ⟨2*J + |a| * volume.real D + 2*C*J,by positivity,?_⟩
  filter_upwards [signed_layer_balance_uniform hn hk hr hs hg hψ a,hband,
    self_mem_nhdsWithin] with t hbal hband' ht
  have ht0 : 0 < t := ht
  obtain ⟨L,H,hm,hLK,hKH,hLR,hRH,hHD,hgap,hthin⟩ := hband'
  intro f W B hf hw hB he hb
  let u := traceDiv W
  let w := traceDiv (fun y => ψ y • W y)
  have hu : IntegrableOn u D volume := layer_integrable hD hG hw
  have hw' : IntegrableOn w D volume := layer_integrable hD hG (layer_smul hψ hw)
  have hd := continuous_signedSupport hn hk
  have hu' : IntegrableOn (fun x => d x * u x) D volume :=
    hu.continuousOn_mul hd.continuousOn hD.1
  have hH : volume H < ⊤ := (measure_mono hHD).trans_lt hD.1.measure_lt_top
  have hfirst : |(∫ x in R t, w x) - ∫ x in K, w x| ≤ 2 * B * (J*t) := by
    apply le_trans (layer_integral_gap hm hRH hKH hLR hLK hH (hw'.mono_set hHD) hB
      (fun x hx => by rw [Real.norm_eq_abs]; exact (hb x (hHD hx.1)).2))
    exact mul_le_mul_of_nonneg_left hgap (by positivity)
  have hsecond : |∫ x in R t, u x| ≤ B * volume.real D := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hRH).trans_lt hH)
      (fun x hx => ?_)).trans (mul_le_mul_of_nonneg_left
        (measureReal_mono (hRH.trans hHD) hD.1.measure_lt_top.ne) hB)
    rw [Real.norm_eq_abs]
    exact (hb x (hHD (hRH hx))).1
  have hlast : |(∫ x in R t, d x * u x) - ∫ x in K, d x * u x| ≤
      2 * (C*t*B) * (J*t) := by
    apply le_trans (layer_integral_gap hm hRH hKH hLR hLK hH (hu'.mono_set hHD)
      (show 0 ≤ C*t*B by positivity) ?_)
    · exact mul_le_mul_of_nonneg_left hgap (by positivity)
    · intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hthin x hx) (hb x (hHD hx.1)).1 (abs_nonneg _) (by positivity)
  have hflux : (∫ x in K, w x) = ∫ y in frontier K, ψ y * f y ∂σ :=
    layer_field_flux hn hk hr hg hψ hw he
  rw [hbal f W hf hw he,← hflux]
  change |t * (∫ x in R t, w x) + a*t^2 * (∫ x in R t, u x) -
      ((∫ x in R t, d x * u x) - ∫ x in K, d x * u x) - t * (∫ x in K, w x)| ≤ _
  rw [show ∀ x y z q : ℝ, t*x + y - z - t*q = t*(x-q)+y-z from
    fun _ _ _ _ => by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul (a*t^2),abs_mul a,abs_of_pos ht0,abs_of_nonneg (sq_nonneg t)]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfirst ht0.le)
    (mul_le_mul_of_nonneg_left hsecond (by positivity))) hlast).trans_eq (by ring)

end Crossing.Contact
end
