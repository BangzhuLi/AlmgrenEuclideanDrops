import Frontier.OpenHessian

/-! Open-domain Alexandrov representatives. -/
open Set Filter MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
noncomputable section
namespace Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {s : Set X} {f : X → ℝ}

/-- Borel second-order data on the whole interior of a convex domain.
Values of the operator away from that interior do not enter the conclusion. -/
theorem ae_convex_hessian_on (hc : ConvexOn ℝ s f) :
    ∃ H : X → X →L[ℝ] X, Measurable H ∧
      ∀ᵐ x ∂μ, x ∈ interior s → HessianAt f (H x) x := by
  classical
  have hi : MeasurableSet (interior s) := isOpen_interior.measurableSet
  have ha := ConvexProximal.ae_quadraticExpansion_convex_open isOpen_interior
    (hc.subset interior_subset hc.1.interior) μ
  have hp : ∀ᵐ x ∂μ.restrict (interior s), ∃ A, HessianAt f A x := by
    apply (ae_restrict_iff' hi).mpr
    filter_upwards [ha] with x hx
    intro hxs
    obtain ⟨v, A, hA, h⟩ := hx hxs
    obtain ⟨hd, rfl, hr⟩ := gradient_relative_on hc hxs hA h
    exact ⟨A, hd, hr, quadratic_nonneg_on hc hxs h, hA, h⟩
  let H := fun x => if h : ∃ A, HessianAt f A x then h.choose else 0
  have hh : ∀ᵐ x ∂μ.restrict (interior s), HessianAt f (H x) x := by
    filter_upwards [hp] with x hx
    simpa only [H, dite_eq_left hx] using hx.choose_spec
  obtain ⟨S, hS, _, hfull, good⟩ := Crossing.Jacobian.core_of_ae hi hh
  have hsub : S ⊆ {z | DifferentiableAt ℝ f z} := fun x hx => (good x hx).1
  have hm : AEMeasurable H (μ.restrict S) :=
    aemeasurable_fderivWithin μ hS (fun x hx => (good x hx).2.1.mono hsub)
  rw [restrict_congr_set hfull] at hm
  refine ⟨hm.mk H, hm.measurable_mk, (ae_restrict_iff' hi).mp ?_⟩
  filter_upwards [hh, hm.ae_eq_mk] with x hx he
  rwa [← he]

end Crossing.Alex
end
