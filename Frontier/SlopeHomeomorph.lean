import Frontier.SlopeSurjective
import Frontier.LipschitzInverse

/-! The original source coordinate of Paper I §§3–4 is a homeomorphism
from the open body onto all of Euclidean space. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}

theorem interior_slope_homeomorph (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) :
    let p := slope (envelope K) u 0
    ∃ e : interior K ≃ₜ Model.X n, (∀ x, e x = p x) ∧
      ∃ C : ℝ≥0, LipschitzWith C e.symm := by
  intro p
  obtain ⟨c,hc',hr⟩ := interior_slope_support hn hk hu hl
  have ha : AntilipschitzWith (Real.toNNReal c⁻¹) (fun x : interior K => p x) := by
    simpa only [sub_add_cancel] using slope_antilipschitz hr hc'
  have hs : Function.Surjective (fun x : interior K => p x) := by
    intro y
    obtain ⟨x,hx,hxy⟩ := interior_slope_surjective hn hk hu hl hc y
    exact ⟨⟨x,hx⟩,hxy⟩
  let e := Equiv.ofBijective (fun x : interior K => p x) ⟨ha.injective,hs⟩
  have hle : LipschitzWith (Real.toNNReal c⁻¹) e.symm := by
    intro x y
    have h := ha (e.symm x) (e.symm y)
    change edist _ _ ≤ _ * edist (e (e.symm x)) (e (e.symm y)) at h
    rwa [e.apply_symm_apply,e.apply_symm_apply] at h
  have he : Continuous e := continuousOn_iff_continuous_domRestrict.mp
    (interior_height_data hn hk hu hl).2.2.2.1
  exact ⟨⟨e,he,hle.continuous⟩,fun _ => rfl,_,hle⟩

theorem interior_slope_inverse (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) :
    let p := slope (envelope K) u 0
    ∃ (T : Model.X n → Model.X n) (C : ℝ≥0),
      LipschitzWith C T ∧ (∀ y, T y ∈ interior K) ∧ LeftInvOn T p (interior K) ∧
      Function.RightInverse T p := by
  intro p
  obtain ⟨e,he,C,hC⟩ := interior_slope_homeomorph hn hk hu hl hc
  refine ⟨fun y => e.symm y,C,fun x y => hC x y,fun y => (e.symm y).property,?_,?_⟩
  · intro x hx
    exact congrArg Subtype.val ((congrArg e.symm (he ⟨x,hx⟩).symm).trans (e.symm_apply_apply _))
  · intro y
    exact (he (e.symm y)).symm.trans (e.apply_symm_apply y)

end Crossing.Contact
end
