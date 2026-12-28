import Frontier.OriginalTrace

/-! At any interior point a supporting affine inequality on an open
neighborhood is equivalent to the inequality on the full effective
domain. The boundary of the domain is allowed to carry finite values. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E Ω V U : Set (Model.X n)} {ψ : Model.X n → ℝ}
  {H : Model.X n → Model.X n →L[ℝ] Model.X n} {B : ℝ}
  {m : Measure (Model.X n)}

theorem support_on_open_iff {x w : Model.X n}
    (hc : ConvexOn ℝ U ψ) (ho : IsOpen Ω) (hi : Ω ⊆ U) (hx : x ∈ Ω) :
    (∀ z ∈ Ω, ψ x + inner ℝ w (z-x) ≤ ψ z) ↔
    (∀ z ∈ U, ψ x + inner ℝ w (z-x) ≤ ψ z) := by
  refine ⟨?_,fun h z hz => h z (hi hz)⟩
  intro h z hz
  let a (t : ℝ) := x + t • (z-x)
  have ha : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto a (𝓝[>] 0) (𝓝 x) := by
    have h₀ : Tendsto a (𝓝[>] 0) (𝓝 (a 0)) := ha.continuousWithinAt
    simpa [a] using h₀
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ a t ∈ Ω := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),ht.eventually (ho.mem_nhds hx)]
      with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨t,hpos,hlt,hmem⟩ := ht'.exists
  have ht₀ : 0 < t := hpos
  have hh := hc.2 (hi hx) hz (sub_nonneg.mpr hlt.le) ht₀.le (sub_add_cancel 1 t)
  rw [show (1-t) • x + t • z = a t by
    simp only [a, smul_sub, sub_smul, one_smul]; abel] at hh
  have hle := (h _ hmem).trans hh
  rw [show a t - x = t • (z-x) by simp [a],real_inner_smul_right,
    smul_eq_mul,smul_eq_mul] at hle
  apply le_of_mul_le_mul_left _ ht₀
  linarith only [hle]

end Crossing.Contact
end
