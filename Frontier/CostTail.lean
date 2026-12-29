module

public import Frontier.CoerciveMoment
public import Frontier.ConvexTranslate

@[expose] public section

/-! A uniform integrable majorant on compact source sets. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- A single cost bound, uniform over the source and integrable on the
whole target. Finite energy supplies the first moment via coercivity. -/
theorem exists_bregman_majorant (hg : Model.potential g) (hk : IsCompact K)
    (hv : volume E ≠ ⊤) (hi : IntegrableOn g E) :
    ∃ F : Model.X n → ℝ≥0∞, Measurable F ∧ (∫⁻ y in E, F y) ≠ ⊤ ∧
      ∀ x ∈ K, ∀ y, ENNReal.ofReal (g y - g x - Model.linearCost g (x,y)) ≤ F y := by
  have hc : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨T,hT⟩ := hk.exists_bound_of_continuousOn (continuous_id (X := Model.X n)).continuousOn
  obtain ⟨L,hL,hgrad⟩ := convex_gradient_bounded_on_compact hg.1 hk
  let f := fun y => |g y| + |M| + L * (‖y‖ + |T|)
  have h1 : IntegrableOn (fun _ => |M|) E := integrableOn_const hv
  have h2 : IntegrableOn (fun _ => |T|) E := integrableOn_const hv
  have hf : IntegrableOn f E :=
    (hi.abs.add h1).add (((integrableOn_id_of_potential hg hv hi).norm.add h2).const_mul L)
  have hm : Continuous f := (hc.abs.add continuous_const).add
    (continuous_const.mul (continuous_norm.add continuous_const))
  refine ⟨fun y => ENNReal.ofReal (f y),hm.measurable.ennreal_ofReal,?_,?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun y => by unfold f; positivity)]
    exact ENNReal.ofReal_ne_top
  intro x hx y
  apply ENNReal.ofReal_le_ofReal
  have hx' : ‖x‖ ≤ |T| := le_trans (hT x hx) (le_abs_self _)
  have hb : -g x ≤ |M| := (neg_le_abs _).trans
    (by rw [← Real.norm_eq_abs]; exact le_trans (hM x hx) (le_abs_self _))
  have hz : -Model.linearCost g (x,y) ≤ L * (‖y‖ + |T|) := by
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm (gradient g x) (y-x)).trans
      (mul_le_mul (hgrad x hx) ((norm_sub_le _ _).trans (add_le_add le_rfl hx')) (norm_nonneg _) hL)
  unfold f
  linarith only [le_abs_self (g y),hb,hz]

end Crossing.Contact
end
