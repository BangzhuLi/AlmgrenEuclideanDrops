module

public import Frontier.ReciprocalBound
public import Frontier.ApproxLift
public import Frontier.AEDiff
public import Frontier.ClipExtend
public import Frontier.SmoothScalar
public import Frontier.NormalLip

@[expose] public section

/-! No second derivatives of the original Lipschitz Z are used. A globally
smooth extension of the boundary normal and the divergence theorem remain
explicit geometric inputs. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {K : Set X} {N Z ξ : X → X} {f β : X → ℝ}
  {δ C D M A Q s : ℝ}

theorem smooth_trace_approx (ht : TraceControl K N Z β δ C D) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : X → ℝ, ContDiff ℝ 2 γ ∧
      TraceControl K N (fun x => γ x • N x) γ δ C D ∧ ∀ y ∈ skin K, |β y - γ y| ≤ ε := by
  let L : ℝ≥0 := ⟨D * δ^2,by positivity⟩
  obtain ⟨F,hF,hb,heq⟩ := clipped_extension (L := L) (by positivity : 0 ≤ C * δ^2)
    ht.2.1 ht.2.2
  obtain ⟨γ,hγ,hl,hb',hap⟩ := smooth_scalar hF hb hε
  refine ⟨γ,hγ,⟨fun _ _ => rfl,fun x _ => hb' x,fun x _ y _ => ?_⟩,fun y hy => ?_⟩
  · rw [← Real.dist_eq]
    exact hl.dist_le_mul x y
  · rw [abs_sub_comm,← heq y hy]
    exact hap y

theorem test_bounds (hk : IsCompact K) (hξ : ContDiff ℝ 2 ξ) :
    ∃ B J : ℝ, 0 ≤ B + J ∧ (∀ y ∈ skin K, ‖fderiv ℝ ξ y‖ ≤ B) ∧
      (∀ y ∈ skin K, |traceDiv ξ y| ≤ J) := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have hD : ContDiff ℝ 1 (fderiv ℝ ξ) := hξ.fderiv_right le_rfl
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨J,hJ⟩ := hk.exists_bound_of_continuousOn
    (T.continuous.comp hD.continuous).continuousOn
  have hK : skin K ⊆ K := fun _ ⟨_,h⟩ => h.1
  refine ⟨|B|,|J|,by positivity,fun y hy => (hB _ (hK hy)).trans (le_abs_self _),?_⟩
  intro y hy
  rw [← Real.norm_eq_abs]
  exact (hJ _ (hK hy)).trans (le_abs_self _)

variable [MeasurableSpace X] {μ σ : Measure X}

/-- Estimate the reciprocal integral by arbitrary scalar trace accuracy. -/
theorem reciprocal_integral_bound (hk : IsCompact K) (hn : NormalData K f N)
    (hN : ContDiff ℝ 2 N) (ht : TraceControl K N Z β δ C D) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hS : MeasurableSet (skin K)) (hσ : σ (skin K) < ∞)
    (hgauss : GaussLaw K N μ σ) (hs : |s| ≤ A * δ^2)
    (hg : ∀ x ∈ skin K, |f x| ≤ M) (hξ : ∀ x ∈ skin K, ‖ξ x‖ ≤ Q)
    (hξ' : ContDiff ℝ 2 ξ) (hf : ContDiff ℝ 2 f)
    (hz : ∃ L : ℝ≥0, LipschitzOnWith L Z K) :
    |∫ x in K, traceDiv (reciprocalField Z ξ f s) x ∂μ| ≤
      (σ (skin K)).toReal * ((D+C*M+A) * δ^2 * Q) := by
  obtain ⟨B,J,hbj,hB,hJ⟩ := test_bounds hk hξ'
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hD : ContDiff ℝ 1 (fderiv ℝ ξ) := hξ'.fderiv_right le_rfl
  obtain ⟨_,hlξ⟩ := (hξ'.of_le h12).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hlf⟩ := (hf.of_le h12).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hld⟩ := hD.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hlz⟩ := hz
  apply gauss_close hgauss hσ (reciprocalField_lipschitzOnWith s hk hlz hlξ hlf hld) hbj
  intro ε hε
  obtain ⟨γ,hγ,hctrl,herr⟩ := smooth_trace_approx ht hc hd hε
  obtain ⟨hY,⟨_,hyl⟩,_,hAct⟩ := smooth_normal_lift s hk hN hγ hξ' hf
  exact ⟨_,reciprocalField_lipschitzOnWith s hk hyl hlξ hlf hld,
    reciprocal_flux_difference f s ht.1 hctrl.1 (fun _ h => (hn.outer h).2.1) herr hB hJ,
    reciprocal_smooth_bound hn hctrl hd hS hσ hgauss hs hg hξ hY hξ'
      (hf.differentiable (by decide)) hAct⟩

end Crossing.Contact
end
