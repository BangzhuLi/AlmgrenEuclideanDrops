module

public import Frontier.LayerClip

@[expose] public section

/-! A clipped test converts a moving sublevel integral to a difference
of two bulk integrals. In particular no derivative of a moving set occurs. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}
variable {D : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}

variable {σ : Measure (Model.X n)}

theorem layer_trace_combination (hw : DifferentiableAt ℝ W x)
    (hd : DifferentiableAt ℝ d x) (hψ : DifferentiableAt ℝ ψ x) (t b : ℝ) :
    traceDiv (fun y => (t * ψ y + b - d y) • W y) x =
      t * traceDiv (fun y => ψ y • W y) x + b * traceDiv W x -
        traceDiv (fun y => d y • W y) x := by
  have he : (fun y => (t * ψ y + b - d y) • W y) =
      (fun y => t • (ψ y • W y) + b • W y - d y • W y) := by
    funext y
    rw [sub_smul,add_smul,mul_smul]
  have h1 := hψ.smul hw
  have h2 := hd.smul hw
  rw [he]
  unfold traceDiv
  erw [fderiv_fun_sub ((h1.const_smul t).add (hw.const_smul b)) h2,
    fderiv_fun_add (h1.const_smul t) (hw.const_smul b),
    fderiv_fun_const_smul h1 t,fderiv_fun_const_smul hw b]
  change LinearMap.trace ℝ (Model.X n) (t • (fderiv ℝ (fun y => ψ y • W y) x).toLinearMap +
    b • (fderiv ℝ W x).toLinearMap - (fderiv ℝ (fun y => d y • W y) x).toLinearMap) = _
  rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem layer_integrable (hk : Model.body K) (hg : GaussLaw K V volume σ)
    (hw : LocallyLipschitz W) : IntegrableOn (traceDiv W) K volume :=
  (hg _ (layer_lip hw hk)).1

theorem layer_trace_integral (hD : Model.body D) (hg : GaussLaw D V volume σ)
    (hd : LocallyLipschitz d) (hψ : LocallyLipschitz ψ) (hw : LocallyLipschitz W)
    (t b : ℝ) (hb : ∀ x ∈ frontier D, t * ψ x + b ≤ d x) :
    let F := D ∩ {x | d x ≤ t * ψ x + b}
    (∫ x in F, traceDiv (fun y => d y • W y) x) =
      t * (∫ x in F, traceDiv (fun y => ψ y • W y) x) + b * ∫ x in F, traceDiv W x := by
  intro F
  have hl : LocallyLipschitz (fun y => t * ψ y + b - d y) :=
    ((layer_smul (LocallyLipschitz.const t) hψ).add (LocallyLipschitz.const b)).sub hd
  have ht := layer_clip_gauss hD hg hl hw (fun x hx => sub_nonpos.mpr (hb x hx))
  simp only [sub_nonneg] at ht
  have hsub : F ⊆ D := inter_subset_left
  have hi := (layer_integrable hD hg (layer_smul hd hw)).mono_set hsub
  have hj := (layer_integrable hD hg (layer_smul hψ hw)).mono_set hsub
  have hk := (layer_integrable hD hg hw).mono_set hsub
  have he : (fun x => t * traceDiv (fun y => ψ y • W y) x + b * traceDiv W x -
      traceDiv (fun y => d y • W y) x) =ᵐ[volume.restrict F]
      traceDiv (fun y => (t * ψ y + b - d y) • W y) := by
    apply ae_mono (Measure.restrict_mono hsub le_rfl)
    filter_upwards [layer_diff hw hD,layer_diff hd hD,layer_diff hψ hD] with x hx hd' hψ'
    exact (layer_trace_combination hx hd' hψ' t b).symm
  have hz := (integral_congr_ae he).trans ht
  erw [integral_sub ((hj.const_mul t).add (hk.const_mul b)) hi,
    integral_add (hj.const_mul t) (hk.const_mul b),integral_const_mul,integral_const_mul] at hz
  exact (sub_eq_zero.mp hz).symm

end Crossing.Contact
end
