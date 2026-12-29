module

public import Frontier.WeakChart

@[expose] public section

/-! A positive trace controls the inverse form. This removes any
dependence of the weak-test cost on the Lipschitz constant of the
source support field when the stationary trace has already been bounded. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

/-- A rank-one comparison. No upper bound on G is needed. -/
theorem form_le_trace_mul_inverse {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {G J : Module.End ℝ X}
    (hG : IsUnit G) (hs : G.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (G x) x)
    (hJ : J.IsSymmetric) (hn : ∀ x, 0 ≤ inner ℝ (J x) x)
    (v : X) :
    inner ℝ (J v) v ≤ LinearMap.trace ℝ X (J*G) * inner ℝ (Ring.inverse G v) v := by
  by_cases hv : v = 0
  · simp [hv]
  let q := Ring.inverse G v
  let α := inner ℝ q v
  have hq : G q = v := by
    unfold q
    rw [← Module.End.mul_apply,Ring.mul_inverse_cancel G hG]
    rfl
  have hq0 : q ≠ 0 := fun h => hv (by rw [← hq,h,map_zero])
  have hα : 0 < α := by
    have h := hp q hq0
    rw [hq,real_inner_comm] at h
    exact h
  have hpos (x : X) : 0 ≤ inner ℝ (G x) x := by
    by_cases hx : x = 0
    · simp [hx]
    exact (hp x hx).le
  let f := (innerSL ℝ v).toLinearMap
  let R := f.smulRight v
  have hR (x : X) : 0 ≤ inner ℝ ((α • G - R) x) x := by
    change 0 ≤ inner ℝ (α • G x - inner ℝ v x • v) x
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    have hz := hpos (inner ℝ v x • q - α • x)
    rw [map_sub,map_smul,map_smul,hq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      hs x q,hq,real_inner_comm q v,real_inner_comm v x] at hz
    apply (mul_nonneg_iff_of_pos_left hα).mp
    unfold α at hz ⊢
    linarith only [hz]
  have he := Crossing.MetricOT.trace_test_nonneg _ J hR hJ hn
  have hr : R * J = (f.comp J).smulRight v := rfl
  rw [sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,hr,LinearMap.trace_smulRight,
    sub_nonneg,LinearMap.trace_mul_comm ℝ G J,mul_comm α] at he
  rw [real_inner_comm]
  exact he

variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
    {L₀ : ℝ≥0} {r δ M : ℝ}

/-- A stationary source trace bound gives the same lower chart estimate
at all slope levels. Only the positive source metric and its symmetry
are used besides the trace bound. -/
theorem lowerChartOn_of_source_trace (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hM : 0 < M)
    (htrace : ∀ᵐ z ∂volume.restrict K,
      inverseCost (slope (envelope K) u δ z) (fderiv ℝ (slope (envelope K) u δ) z) ≤ M)
    (L : ℝ) : LowerChartOn K (slope (envelope K) u δ) L M⁻¹ := by
  let p := slope (envelope K) u δ
  have hfr : ∀ᵐ z ∂(volume : Measure (Model.X n)), z ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  filter_upwards [ae_restrict_mem hk.1.measurableSet, ae_restrict_of_ae hfr,
    hl.ae_differentiableWithinAt (μ := volume) hk.1.measurableSet, htrace] with z hz hzf hdu ht
  intro _ v
  have hi : z ∈ interior K := by
    by_contra h
    exact hzf ⟨subset_closure hz,h⟩
  have hn := mem_interior_iff_mem_nhds.mp hi
  have hp : DifferentiableAt ℝ p z :=
    envelope_slope_differentiable hk hu hl hδ hi (hdu.differentiableAt hn)
  let G := (fderiv ℝ p z).toLinearMap
  let J := (fderiv ℝ normal (p z)).toLinearMap
  have hsg : G.IsSymmetric := symmetric_support_derivative hk.2.1 hk.2.2
    (fun _ => envelope_slope_gradient hk hu hl hδ) hz hp.hasFDerivAt.hasFDerivWithinAt
  have hun : IsUnit G := (envelope_slope_inverse_bound hk hr hu hδ hδ' hi hp).1
  have hpos (w) (hw : w ≠ 0) : 0 < inner ℝ (G w) w := by
    apply lt_of_lt_of_le _ (envelope_slope_deriv_lower hk hr hu hδ hδ' hi hp w)
    positivity
  have hsJ : J.IsSymmetric := by
    intro x y
    unfold J
    rw [(normal_deriv (p z)).fderiv]
    change inner ℝ ((W (p z))⁻¹ • Crossing.Jacobian.bend (p z) x) y =
      inner ℝ x ((W (p z))⁻¹ • Crossing.Jacobian.bend (p z) y)
    rw [real_inner_smul_left,real_inner_smul_right]
    exact congrArg ((W (p z))⁻¹ * ·) (bend_symm (p z) x y)
  have hJ (w) : 0 ≤ inner ℝ (J w) w := by
    unfold J
    rw [(normal_deriv (p z)).fderiv]
    change 0 ≤ inner ℝ ((W (p z))⁻¹ • Crossing.Jacobian.bend (p z) w) w
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr (W_pos _).le) (Crossing.Jacobian.bend_nonneg _ _)
  have hq : 0 ≤ inner ℝ (Ring.inverse G v) v := by
    by_cases h0 : Ring.inverse G v = 0
    · simp [h0]
    have hq' := (hpos _ h0).le
    rw [← Module.End.mul_apply,Ring.mul_inverse_cancel G hun,Module.End.one_apply] at hq'
    rwa [real_inner_comm]
  apply (inv_mul_le_iff₀ hM).mpr
  exact (form_le_trace_mul_inverse hun hsg hpos hsJ hJ v).trans (mul_le_mul_of_nonneg_right ht hq)

#print axioms form_le_trace_mul_inverse
#print axioms lowerChartOn_of_source_trace

end Crossing.Contact
end
