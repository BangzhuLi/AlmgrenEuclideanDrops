module

public import Frontier.WeakLink

@[expose] public section

/-! The lower chart estimate in (9.2) controls the *excess* of the
regular inverse trace. The loss is paid by the existing transport
density J. No density or singular derivative of the zero extension is
assumed. -/
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT

variable {n : ℕ} {K E V : Set (Model.X n)} {p T D : Model.X n → Model.X n}
  {J β φ Φ ψ j h : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {r d s L c a ρ : ℝ} {z : Model.X n} {B C R S : ℝ≥0}

theorem InverseExcess.trace_of_chart
    {G N : Module.End ℝ (Model.X n)} {A P : Model.X n →L[ℝ] Model.X n}
    {j b : ℝ} (he : InverseExcess G N A.toLinearMap b j)
    (hA : A.toLinearMap.IsSymmetric) (hpos : ∀ v, 0 ≤ inner ℝ (A v) v)
    (hPG : P.toLinearMap * G = 1) (hb : 0 < b) (hj : 0 ≤ j)
    (ha : b⁻¹ ≤ a) (hr : 0 < ρ)
    (hlow : ∀ v, ρ * inner ℝ (fderiv ℝ normal z v) v ≤ inner ℝ (P v) v) :
    inverseCost z A ≤ n / ρ + (a / ρ) * j := by
  obtain ⟨X,_,_,hX,_,hsmall⟩ := he
  have h₁ : P.toLinearMap * A.toLinearMap = X := by
    rw [← hX, ← mul_assoc, hPG, one_mul]
  have h₂ (v) : 0 ≤ inner ℝ
      ((P.toLinearMap - ρ • (fderiv ℝ normal z).toLinearMap) v) v := by
    change 0 ≤ inner ℝ (P v - ρ • fderiv ℝ normal z v) v
    rw [inner_sub_left,real_inner_smul_left,sub_nonneg]
    exact hlow v
  have h₃ := trace_test_nonneg _ A.toLinearMap h₂ hA hpos
  rw [sub_mul, smul_mul_assoc, h₁, map_sub, map_smul, smul_eq_mul, sub_nonneg] at h₃
  have h₄ : LinearMap.trace ℝ (Model.X n) X - n ≤ a * j := by
    have hdim : Module.finrank ℝ (Model.X n) = n := by simp [Model.X]
    rw [hdim] at hsmall
    exact ((le_inv_mul_iff₀ hb).mpr hsmall).trans (mul_le_mul_of_nonneg_right ha hj)
  change ρ * inverseCost z A ≤ _ at h₃
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hr]
  linarith only [h₃,h₄]

/-- A lower comparison of the inverse chart with the normal
derivative is a purely source-side statement. -/
def LowerChartOn (K : Set (Model.X n)) (p : Model.X n → Model.X n) (L ρ : ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict K, ‖p x‖ ≤ L →
    ∀ v, ρ * inner ℝ (fderiv ℝ normal (p x) v) v ≤
      inner ℝ (Ring.inverse (fderiv ℝ p x).toLinearMap v) v

theorem TransportDefect.chart_trace
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hk : Model.body K) (hp : ContinuousOn p K)
    (hT : LipschitzWith B T) (hinv : LeftInvOn T p K)
    (ha : AntilipschitzWith S (fun x : K => p x))
    (hr : 0 < ρ) (hlow : LowerChartOn K p L ρ)
    (hb : ∀ x ∈ K, ‖p x‖ ≤ L → 0 < β x ∧ (β x)⁻¹ ≤ a) :
    ∀ᵐ y ∂volume.restrict E, ‖gradient ψ y‖ ≤ L →
      inverseCost (gradient ψ y) (U y) ≤ n / ρ + (a / ρ) * J (T (gradient ψ y)) := by
  have hfr : ∀ᵐ x ∂(volume : Measure (Model.X n)), x ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  have hall := (ae_restrict_mem hk.1.measurableSet).and ((ae_restrict_of_ae hfr).and
    (ht.slope.and (hd.nonneg.and (hd.controls.and hlow))))
  obtain ⟨hmap,heq⟩ := inverse_target_push ht hk.1 hp hT hinv
  rw [← hmap] at hall
  have hm := (hT.continuous.measurable.comp (gradient_measurable ψ)).aemeasurable
    (μ := volume.restrict E)
  filter_upwards [ae_of_ae_map hm hall, heq, ht.right, ae_restrict_of_ae ht.inverse_hessian.2]
    with y hy he hr' hU
  intro hL
  let x := T (gradient ψ y)
  obtain ⟨hx,hn,hp',hj,hdef,hlo⟩ := hy
  have hi : x ∈ interior K := by
    by_contra h
    exact hn ⟨subset_closure hx,h⟩
  have hfy : gradient Φ (p x) = y := by rw [show p x = gradient ψ y from he.symm, hr']
  have hpx : ‖p x‖ ≤ L := by rw [show p x = gradient ψ y from he.symm]; exact hL
  obtain ⟨hb',ha'⟩ := hb x hx hpx
  let G := (fderiv ℝ p x).toLinearMap
  have hu : IsUnit G := by
    have hG := (inverse_derivative_on_image ha hT hinv hi hp'.1).2
    exact ⟨⟨G,_,hG.2.1,hG.1⟩,rfl⟩
  change InverseExcess G (H (p x)).toLinearMap (U (gradient Φ (p x))).toLinearMap
    (β x) (J x) at hdef
  rw [hfy] at hdef
  change inverseCost (gradient ψ y) (U y) ≤ n / ρ + (a / ρ) * J x
  rw [show gradient ψ y = p x from he]
  exact hdef.trace_of_chart (P := (Ring.inverse G).toContinuousLinearMap)
    hU.2.2.2.1 (fun t => by rw [real_inner_comm]; exact hU.2.2.1 t)
    (Ring.inverse_mul_cancel G hu) hb' hj ha' hr (hlo hpx)


end Crossing.Contact
end
