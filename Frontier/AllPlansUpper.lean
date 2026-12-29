module

public import Frontier.ConvexTranslate
public import Frontier.BregmanIntegral

@[expose] public section

/-! An upper bound for the Bregman-corrected energy gap controls the
linear comparison functional of every coupling. -/
open Set MeasureTheory
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K F : Set (Model.X n)} {g : Model.X n → ℝ} {c : ℝ}

/-- Use the infimum bound in the direction valid for every plan.
No optimizer, sign of the error, or separate volume identity is needed. -/
theorem all_plans_upper (hk : IsCompact K) (hfK : Model.finitePerimeter K)
    (hbF : Bornology.IsBounded F) (hfF : Model.finitePerimeter F) (hg : Model.potential g)
    (h : Model.energy g F ≤ Model.energy g K + (Model.bregman g K F : EReal) + (c : EReal))
    {π : Measure (Model.X n × Model.X n)} (hπ : Model.coupling K F π) :
    (Model.perimeter F).toReal - (Model.perimeter K).toReal +
      (∫ z, Model.linearCost g z ∂π) ≤ c := by
  have hc : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  have hi : IntegrableOn g K := hc.continuousOn.integrableOn_compact hk
  have hj : IntegrableOn g F :=
    (hc.continuousOn.integrableOn_compact hbF.isCompact_closure).mono_set subset_closure
  have hl := coupling_linear_integrable_convex hg.1 hk hbF hfF.1 hπ
  obtain ⟨hiB,hB⟩ := integral_bregmanCost hπ hi hj hl
  have h' : Model.energy g F ≤
      Model.energy g K + ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) + (c : EReal) :=
    h.trans (add_le_add (add_le_add le_rfl (bregman_le_plan hg.1 hπ hiB)) le_rfl)
  rw [energy_eq_real_bounded hfF hbF hg, energy_eq_real_bounded hfK hk.isBounded hg,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hB] at h'
  linarith only [h']

end Crossing.Contact
