module

public import Frontier.LayerControl
public import Frontier.MovingSurface

@[expose] public section

/-! Moving weights with controlled amplitude and scaled Lipschitz norm.
The result is on the original convex hull deformation, including for
nonconstant sign-changing speeds. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

open MeasureTheory.Measure
variable {F : ℝ → Model.X n → ℝ} {h : ℝ → ℝ} {H : Model.X n → ℝ}

theorem moving_integral_limit (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hc : areaScale n c)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ)
    (hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < h t)
    (hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), h t ≤ 1)
    (hscale : Tendsto (fun t => t / h t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hF : ∀ E : Set (Model.X n), IsCompact E → ∃ B : ℝ≥0,
      ∀ᶠ t in 𝓝[>] (0:ℝ), LocallyLipschitz (F t) ∧
        (∀ x ∈ E, |F t x| ≤ B) ∧ LipschitzOnWith B (fun x => h t * F t x) E)
    (hae : ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      Tendsto (fun t => F t x) (𝓝[>] (0:ℝ)) (𝓝 (H x))) :
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    Tendsto (fun t => ((∫ x in normalVariation K ψ t, F t x) - ∫ x in K, F t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ x, H x * ψ x ∂μ)) := by
  intro μ
  let D := K + closedBall (0 : Model.X n) 1
  obtain ⟨hD,hKD,_⟩ := layer_ambient hk
  obtain ⟨E,hE,hDE⟩ := compact_collar hD.1
  obtain ⟨B,hB⟩ := hF E hE
  obtain ⟨L,U,hU,hEq⟩ := norm_extension_collar hn hk hr hs
  have hl : LocallyLipschitz ψ := by simpa using hconc.neg.locallyLipschitz.neg
  obtain ⟨J,hJ,hdiv⟩ := compact_trace_smul_bound hE hU.locallyLipschitz B
  obtain ⟨J',hJ',hdiv'⟩ := compact_trace_smul_bound hE (layer_smul hl hU.locallyLipschitz) B
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (F t) ∧ ∀ x ∈ D, |F t x| ≤ B := by
    filter_upwards [hB] with t ht
    exact ⟨ht.1.continuous,fun x hx => ht.2.1 x (interior_subset (hDE hx))⟩
  have hbd := moving_surface_limit (M := B) hn hk hr hs hc.1 hψ
    (hf.mono fun _ ht => ⟨ht.1,fun x hx => ht.2 x (hKD hx)⟩) hae
  refine moving_hull_rate hn hk hr hs (hc.2 K r hk hr hs).2 hψ hconc hpos hscale
    B.coe_nonneg (add_nonneg hJ hJ') hf ?_ hbd
  filter_upwards [hB,hsmall,hpos] with t ht h1 hp
  let g := fun x => h t * F t x
  have hg : LocallyLipschitz g := by
    simpa only [smul_eq_mul] using layer_smul (LocallyLipschitz.const (h t)) ht.1
  have hb : ∀ x ∈ E, |g x| ≤ B := by
    intro x hx
    dsimp only [g]
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (ht.2.1 x hx)
  refine ⟨_,layer_smul hg hU.locallyLipschitz,?_,?_⟩
  · intro x hx
    rw [real_inner_smul_right,hEq x hx,real_inner_self_eq_norm_sq,
      ((signed_collar hn hk hr hs).2.1 x hx).1,one_pow,mul_one]
  · intro x hx
    refine ⟨(hdiv g ht.2.2 hb x (hDE hx)).trans (le_add_of_nonneg_right hJ'),?_⟩
    have he : (fun y => ψ y • (g y • U y)) = (fun y => g y • (ψ y • U y)) :=
      funext fun y => smul_comm _ _ _
    rw [he]
    exact (hdiv' g ht.2.2 hb x (hDE hx)).trans (le_add_of_nonneg_left hJ)

end Crossing.Contact
end
