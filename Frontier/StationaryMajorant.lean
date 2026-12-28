import Frontier.StationaryCompletion
import Frontier.StationaryBalance

/-! A coercive majorant agrees with the original potential as a germ
at every point of the compact source. Its energy at any compact body
bounds the original energy above, with equality at the source. -/
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g f : Model.X n → ℝ} {a : ℝ}

/-- The majorant can be fixed before choosing any perturbation. -/
theorem coercive_majorant_on_compact (hc : ConvexOn ℝ univ g) (hk : IsCompact K) :
    ∃ f, Model.potential f ∧ g ≤ f ∧ EqOn f g K ∧ EqOn (gradient f) (gradient g) K := by
  obtain ⟨u,hu,he,_⟩ := coercive_completion_on_compact hc hk
  let f := fun x => max (g x) (u x)
  have hf : ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
    intro x hx
    filter_upwards [he x hx] with y hy
    exact (congrArg (max (g y)) hy).trans (max_self _)
  refine ⟨f,⟨hc.sup hu.1,?_⟩,fun _ => le_max_left _ _,
    fun x hx => (hf x hx).self_of_nhds,?_⟩
  · intro C
    obtain ⟨R,hR⟩ := hu.2 C
    exact ⟨R,fun x hx => (hR x hx).trans (le_max_right _ _)⟩
  · intro x hx
    unfold gradient
    rw [(hf x hx).fderiv_eq]

/-- The lower bound for the noncoercive input is deduced from force
balance. Neither the energy inequality nor the gradient agreement at
the source requires gradient agreement at the competitor. -/
theorem stationary_majorant_minimizer (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ f, Model.potential f ∧ Model.minimizer f (volume K).toReal K ∧
      Model.energy f K = Model.energy g K ∧ EqOn (gradient f) (gradient g) K ∧
      ∀ E, Model.body E → Model.energy g E ≤ Model.energy f E := by
  obtain ⟨f,hf,hgf,he,hgrad⟩ := coercive_majorant_on_compact hc h.1.1
  have hm := stationary_convex_min_completion hn hg hc h hf hgrad
  have hv : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (isOpen_interior.measure_pos volume h.1.2.2)
      (measure_mono interior_subset)).ne' h.1.1.measure_ne_top
  have hb := stationary_bddBelow (by omega) hg hc h
  refine ⟨f,hf,convex_min_global hn hv hf hm,?_,hgrad,?_⟩
  · have hk := geometric_finite_perimeter h
    rw [energy_eq_real_bounded hk h.1.1.isBounded hf,energy_eq_real hk h.1.1.measure_ne_top
      hb (hg.continuous.continuousOn.integrableOn_compact h.1.1)]
    have heq : (∫ x in K, f x) = ∫ x in K, g x :=
      setIntegral_congr_fun h.1.1.measurableSet he
    rw [heq]
  intro E hE
  have hp : Model.finitePerimeter E := ⟨hE.1.measurableSet,body_perimeter_lt_top hE⟩
  have hi : IntegrableOn g E := hg.continuous.continuousOn.integrableOn_compact hE.1
  have hj : IntegrableOn f E := hf.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact hE.1
  rw [energy_eq_real hp hE.1.measure_ne_top hb hi,energy_eq_real_bounded hp hE.1.isBounded hf,
    EReal.coe_le_coe_iff]
  exact add_le_add le_rfl (integral_mono hi hj hgf)

end Crossing.Contact
end
