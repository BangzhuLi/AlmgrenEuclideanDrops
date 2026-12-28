import Frontier.LayerFluxPassage

/-! Distributional perimeter pairing used for the boundary term.
An oriented measure on (point, outer unit normal) is used here,
so Borel weights need not have continuous approximations from below. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {k : Model.X n → ℝ}
  {V : Model.X n → Model.X n} {C A B : ℝ}

structure FluxBoundary (E : Set (Model.X n)) (σ : Measure (Model.X n × Model.X n)) : Prop where
  mass : σ univ = Model.perimeter E
  unit : ∀ᵐ z ∂σ, ‖z.2‖ = 1
  gauss : ∀ V : Model.X n → Model.X n, ContDiff ℝ 1 V → (∃ B, ∀ y, ‖V y‖ ≤ B) →
    IntegrableOn (traceDiv V) E →
    (∫ y in E, traceDiv V y) = ∫ z, inner ℝ z.2 (V z.1) ∂σ

theorem FluxBoundary.pairing (hs : FluxBoundary E σ) (hf : Model.finitePerimeter E)
    (hV : ContDiff ℝ 1 V) (hi : IntegrableOn (traceDiv V) E) (hB : ∀ y, ‖V y‖ ≤ B)
    (hk : Measurable k) (ha : ∀ y, |k y| ≤ A)
    (hdom : ∀ y ν, ‖ν‖ = 1 → k y + inner ℝ ν (V y) ≤ C) :
    (∫ z, k z.1 ∂σ) + (∫ y in E, traceDiv V y) ≤ C * (Model.perimeter E).toReal := by
  let : IsFiniteMeasure σ := ⟨hs.mass.trans_lt hf.2⟩
  have hk' : Integrable (fun z => k z.1) σ :=
    (integrable_const A).mono' (hk.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact ha z.1)
  have hI : Integrable (fun z => inner ℝ z.2 (V z.1)) σ := by
    refine (integrable_const B).mono'
      (continuous_snd.inner (hV.continuous.comp continuous_fst)).aestronglyMeasurable ?_
    filter_upwards [hs.unit] with z hz
    simpa only [hz,one_mul] using (norm_inner_le_norm (𝕜 := ℝ) z.2 (V z.1)).trans
      (mul_le_mul_of_nonneg_left (hB z.1) (norm_nonneg z.2))
  rw [hs.gauss V hV ⟨B,hB⟩ hi,← integral_add hk' hI]
  refine (integral_mono_ae (hk'.add hI) (integrable_const C)
    (hs.unit.mono fun z hz => hdom z.1 z.2 hz)).trans_eq ?_
  rw [integral_const,Measure.real,hs.mass,smul_eq_mul,mul_comm]

end Crossing.Contact
end
