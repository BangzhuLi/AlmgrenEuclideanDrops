module

public import Frontier.RankSupport
public import Frontier.RankKernel

@[expose] public section

/-! Differential identities for the radial test. Symmetry cancels the
gradient of the second difference without differentiating its drift. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {V : T → ℝ} {F : T → T} {A : T → T →L[ℝ] T} {x : T}
  {φ q : ℝ → ℝ} {R ε l B L M : ℝ}


def rankFlux (A : T → T →L[ℝ] T) (V : T → ℝ) (F : T → T)
    (φ q : ℝ → ℝ) (x : T) : T :=
  φ ‖x‖ • F x + (V x * q ‖x‖) • A x x

omit [FiniteDimensional ℝ T] in
theorem rank_norm_diff (hx : 0 < ‖x‖) (w : T) :
    fderiv ℝ (fun a : T => ‖a‖) x w = inner ℝ x w / ‖x‖ := by
  have hd := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ (norm_pos_iff.mp hx)
  have hh : HasFDerivAt (fun a : T => ‖a‖) (fderiv ℝ (fun a : T => ‖a‖) x) x := hd.hasFDerivAt
  have he := (hh.mul hh).unique (show HasFDerivAt (fun a : T => ‖a‖ * ‖a‖)
      (2 • innerSL ℝ x) x by
    simpa only [sq] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
  have h := DFunLike.congr_fun he w
  simp only [two_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply] at h
  apply (eq_div_iff hx.ne').mpr
  linarith only [h]

omit [FiniteDimensional ℝ T] in
theorem rank_weight_diff (hx : 0 < ‖x‖) (hφ : HasDerivAt φ l ‖x‖) :
    DifferentiableAt ℝ (fun a : T => φ ‖a‖) x ∧
    ∀ w, fderiv ℝ (fun a : T => φ ‖a‖) x w = l * (inner ℝ x w / ‖x‖) := by
  have hd : DifferentiableAt ℝ (fun a : T => ‖a‖) x :=
    differentiableAt_id.norm ℝ (norm_pos_iff.mp hx)
  have he := hφ.comp_hasFDerivAt x hd.hasFDerivAt
  refine ⟨he.differentiableAt,fun w => ?_⟩
  change fderiv ℝ (φ ∘ (fun a : T => ‖a‖)) x w = _
  rw [he.fderiv,_root_.smul_apply,smul_eq_mul,rank_norm_diff hx]

theorem rank_trace_smul (hv : DifferentiableAt ℝ V x) (hf : DifferentiableAt ℝ F x) :
    traceDiv (fun a => V a • F a) x = V x * traceDiv F x + fderiv ℝ V x (F x) := by
  rw [traceDiv,(hv.hasFDerivAt.fun_smul hf.hasFDerivAt).fderiv]
  change LinearMap.trace ℝ T (V x • (fderiv ℝ F x).toLinearMap +
    (fderiv ℝ V x).toLinearMap.smulRight (F x)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  rfl

omit [FiniteDimensional ℝ T] in
theorem rank_trace_add {G : T → T} (hf : DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ G x) :
    traceDiv (fun a => F a + G a) x = traceDiv F x + traceDiv G x := by
  rw [traceDiv,(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  exact map_add (LinearMap.trace ℝ T) (fderiv ℝ F x).toLinearMap (fderiv ℝ G x).toLinearMap

theorem rankFlux_trace (hx : 0 < ‖x‖)
    (hφ : HasDerivAt φ (-(‖x‖*q ‖x‖)) ‖x‖) (hq : HasDerivAt q l ‖x‖)
    (hV : DifferentiableAt ℝ V x) (hF : DifferentiableAt ℝ F x) (hA : DifferentiableAt ℝ A x)
    (hs : ∀ v w, inner ℝ (A x v) w = inner ℝ v (A x w)) :
    traceDiv (rankFlux A V F φ q) x = φ ‖x‖ * traceDiv F x +
      V x * q ‖x‖ * traceDiv (fun a => A a a) x +
      V x * l * (inner ℝ x (A x x) / ‖x‖) -
      q ‖x‖ * inner ℝ x (F x - A x (gradient V x)) := by
  obtain ⟨hφ',eφ⟩ := rank_weight_diff hx hφ
  obtain ⟨hq',eq⟩ := rank_weight_diff hx hq
  have hA' : DifferentiableAt ℝ (fun a => A a a) x := hA.clm_apply differentiableAt_id
  have hB : DifferentiableAt ℝ (fun a => V a * q ‖a‖) x := hV.mul hq'
  have h₁ : DifferentiableAt ℝ (fun a => φ ‖a‖ • F a) x := hφ'.smul hF
  have h₂ : DifferentiableAt ℝ (fun a => (V a * q ‖a‖) • A a a) x := hB.smul hA'
  unfold rankFlux
  rw [rank_trace_add h₁ h₂,
    rank_trace_smul hφ' hF,rank_trace_smul hB hA',eφ,
    (hV.hasFDerivAt.fun_mul hq'.hasFDerivAt).fderiv,_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,eq,
    hV.hasGradientAt.fderiv_apply,inner_sub_right,← hs x (gradient V x),real_inner_comm (A x x) (gradient V x)]
  field_simp
  ring

end Crossing.Contact
end
