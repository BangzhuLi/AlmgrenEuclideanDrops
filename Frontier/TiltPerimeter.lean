module

public import Frontier.BodyPerimeter
public import Frontier.VariationTilt

@[expose] public section
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open scoped Pointwise
variable {φ : Model.X n → ℝ} {M A ρ : ℝ} {v : Model.X n}

open MeasureTheory LiMath.Analysis
open scoped ENNReal

/-- A quadratic perimeter error. The convex body's supports need not be unique. -/
theorem perimeter_error_of_tilt (hk : Model.body K)
    {W : Model.X n → Model.X n} (hw : ContDiff ℝ 1 W)
    (hW : ∀ x, ‖W x‖ ≤ 1) {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (hs : ∀ x v, Outer K x v → ‖W x‖ = 1 ∧ ‖v-W x‖ ≤ δ) :
    0 ≤ (Model.perimeter K).toReal - (∫ x in K, traceDiv W x) ∧
    (Model.perimeter K).toReal - (∫ x in K, traceDiv W x) ≤
      δ^2 * (Model.perimeter K).toReal := by
  let I := ∫ x in K, traceDiv W x
  let P := (Model.perimeter K).toReal
  have hlow : I ≤ P := (ENNReal.ofReal_le_iff_le_toReal (body_perimeter_lt_top hk).ne).mp
    (perimeter_test_bounded hk.1.isBounded hw hW)
  refine ⟨sub_nonneg.mpr hlow,?_⟩
  have ha : 0 < 1 - δ^2 := by nlinarith
  have hu : ∀ x v, Outer K x v → 1 - δ^2 < inner ℝ v (W x) := by
    intro y u ho
    obtain ⟨he,hl⟩ := hs y u ho
    have h := pow_le_pow_left₀ (norm_nonneg _) hl 2
    rw [norm_sub_sq_real,ho.2.1,he] at h
    linarith only [h,sq_pos_of_pos hd]
  have hI : 0 ≤ I := outward_flux hk.1 hk.2.1 hw (fun y u ho => ha.trans (hu y u ho))
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (perimeter_le_of_outward hk hw ha hu)
  change P ≤ (ENNReal.ofReal (I / (1 - δ^2))).toReal at h
  rw [ENNReal.toReal_ofReal (div_nonneg hI ha.le),le_div_iff₀ ha] at h
  change P-I ≤ δ^2 * P
  linarith only [h]

/-- The field may depend on time and on a smoothing parameter. -/
theorem eventually_variation_perimeter_error (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hf : ConcaveOn ℝ univ φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let E := normalVariation K φ t
      Model.body E ∧ Model.perimeter E < ⊤ ∧
      ∀ W : Model.X n → Model.X n, ContDiff ℝ 1 W → (∀ x, ‖W x‖ ≤ 1) →
      ∀ b : ℝ, 0 ≤ b → C*t+b < 1 →
        (∀ x, |signedSupport K x| ≤ C*t →
          ‖W x‖ = 1 ∧ ‖gradient (signedSupport K) x - W x‖ ≤ b) →
        0 ≤ (Model.perimeter E).toReal - (∫ x in E, traceDiv W x) ∧
        (Model.perimeter E).toReal - (∫ x in E, traceDiv W x) ≤
          (C*t+b)^2 * (Model.perimeter E).toReal := by
  obtain ⟨C,hC,h⟩ := eventually_variation_tilt hn hk hr hs hφ hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t he ht
  have ht' : 0 < t := ht
  refine ⟨he.1,body_perimeter_lt_top he.1,fun W hw hW b hb hb1 hwb =>
    perimeter_error_of_tilt he.1 hw hW (add_pos_of_pos_of_nonneg (mul_pos hC ht') hb) hb1 ?_⟩
  intro y u ho
  obtain ⟨hx,_,_,hh⟩ := he.2 y u ho
  obtain ⟨heq,hle⟩ := hwb y hx
  exact ⟨heq,(norm_sub_le_norm_sub_add_norm_sub u _ _).trans (add_le_add hh hle)⟩


end Crossing.Contact
end
