import Frontier.FiniteFlux
import Frontier.FluxPairing

/-! The linear space of bounded C¹ fields with integrable divergence
on the target. Integrability is local to the set, not to the ambient space. -/
open MeasureTheory Set Filter LiMath.Analysis
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {V W : Model.X n → Model.X n}

private theorem div_sum (hv : ContDiff ℝ 1 V) (hw : ContDiff ℝ 1 W) :
    traceDiv (V + W) = fun x => traceDiv V x + traceDiv W x := by
  funext x
  unfold traceDiv
  rw [fderiv_add (hv.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x),
    ContinuousLinearMap.toLinearMap_add,map_add]

private theorem div_scale (hv : ContDiff ℝ 1 V) (r : ℝ) :
    traceDiv (r • V) = fun x => r • traceDiv V x := by
  funext x
  unfold traceDiv
  rw [fderiv_const_smul (hv.differentiable one_ne_zero x),
    ContinuousLinearMap.toLinearMap_smul,map_smul]

def fluxFields (E : Set (Model.X n)) : Submodule ℝ (Model.X n → Model.X n) where
  carrier := {V | ContDiff ℝ 1 V ∧ (∃ C, ∀ x, ‖V x‖ ≤ C) ∧ IntegrableOn (traceDiv V) E}
  zero_mem' := by
    refine ⟨(show ContDiff ℝ 1 (fun _ : Model.X n => (0:Model.X n)) from
      contDiff_const),⟨0,fun x => by simp⟩,?_⟩
    have he : traceDiv (0 : Model.X n → Model.X n) = 0 := by
      funext x
      simp [traceDiv]
    rw [he]
    exact integrable_zero _ _ _
  add_mem' := by
    rintro V W ⟨hv,⟨A,hA⟩,hi⟩ ⟨hw,⟨B,hB⟩,hj⟩
    refine ⟨hv.add hw,⟨A+B,fun x =>
      (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩,?_⟩
    rw [div_sum hv hw]
    exact hi.add hj
  smul_mem' := by
    rintro r V ⟨hv,⟨A,hA⟩,hi⟩
    refine ⟨hv.const_smul r,⟨‖r‖*A,fun x => ?_⟩,?_⟩
    · rw [Pi.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)
    rw [div_scale hv]
    exact hi.smul r

def totalDiv (E : Set (Model.X n)) : fluxFields E →ₗ[ℝ] ℝ where
  toFun W := ∫ x in E, traceDiv W.val x
  map_add' := by
    intro V W
    change (∫ x in E, traceDiv (V.val + W.val) x) = _
    rw [div_sum V.property.1 W.property.1,integral_add V.property.2.2 W.property.2.2]
  map_smul' := by
    intro r V
    change (∫ x in E, traceDiv (r • V.val) x) = _
    rw [div_scale V.property.1,integral_smul]
    rfl

/-- Augment the test by a scalar so that constant traces have the desired
mass. Choosing a minus sign reduces positivity to the perimeter inequality. -/
def signedDiv (E : Set (Model.X n)) : ℝ × fluxFields E →ₗ[ℝ] ℝ where
  toFun w := w.1 * (Model.perimeter E).toReal - totalDiv E w.2
  map_add' := by
    intro v w
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    ring
  map_smul' := by
    intro c v
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_eq_mul]
    ring

end Crossing.Contact
end
