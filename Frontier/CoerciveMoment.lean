module

public import Frontier.EnergyBridge

@[expose] public section

/-! First moments of sets with finite potential integral. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

theorem coercive_first_moment_bound (hg : Model.potential g) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, ‖y‖ ≤ R * ((1 + |g 0|) + |g y|) := by
  obtain ⟨r,hr⟩ := hg.2 (g 0 + 1)
  let R := max 1 r
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R,hR,fun y => ?_⟩
  rcases lt_or_ge ‖y‖ R with hy|hy
  · exact hy.le.trans (le_mul_of_one_le_right hR.le
      (by linarith only [abs_nonneg (g 0),abs_nonneg (g y)]))
  have hny := hR.trans_le hy
  let t := R / ‖y‖
  have ht : 0 < t := div_pos hR hny
  have h1 : t ≤ 1 := (div_le_one hny).mpr hy
  have hz : ‖t • y‖ = R := by
    rw [norm_smul_of_nonneg ht.le]
    exact div_mul_cancel₀ _ hny.ne'
  have hb := hr (t • y) (by rw [hz]; exact le_max_right _ _)
  have hc := hg.1.2 (mem_univ y) (mem_univ 0) ht.le (sub_nonneg.mpr h1)
    (show t + (1 - t) = 1 by ring)
  simp only [smul_zero, add_zero,smul_eq_mul] at hc
  have hu : 1 ≤ t * (g y - g 0) := by linarith only [hb,hc]
  rw [show t = R / ‖y‖ from rfl,div_mul_eq_mul_div,le_div_iff₀ hny,one_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left
    (by linarith only [neg_le_abs (g 0),le_abs_self (g y)]) hR.le)

theorem integrableOn_id_of_potential (hg : Model.potential g)
    (hv : volume K ≠ ⊤) (hi : IntegrableOn g K) : IntegrableOn id K := by
  obtain ⟨R,_,hR⟩ := coercive_first_moment_bound hg
  have h : IntegrableOn (fun _ => 1 + |g 0|) K := integrableOn_const hv
  exact Integrable.mono' ((h.add hi.abs).const_mul R) measurable_id.aestronglyMeasurable
    (Eventually.of_forall hR)

end Crossing.Contact
end
