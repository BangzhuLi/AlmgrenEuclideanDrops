import Frontier.TranslatePlanOptimal

/-! The global uniqueness question reduces to a statement about every
joint law on the unnormalized source with equal gradients. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {v : ℝ} {a : Model.X n}
  {g : Model.X n → ℝ} {π ρ : Measure (Model.X n × Model.X n)}


theorem translated_plan_unique_iff_diagonal (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) :
    (∃! π, Model.coupling K E π ∧
      (∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π) = Model.bregman g K E) ↔
    (∀ ρ : Measure (Model.X n × Model.X n), ρ.map Prod.fst = volume.restrict K →
      ρ.map Prod.snd = volume.restrict K →
      (∀ᵐ z ∂ρ, gradient g z.1 = gradient g z.2) →
      ρ = (volume.restrict K).map (fun x => (x,x))) := by
  have hdiag := translated_diagonal_optimal hn hv hg hm ha
  constructor
  · intro hu ρ h₁ h₂ hgrad
    have hp := translate_plan_forward hm.1.1.measurableSet ha (self_coupling_of_maps hm.1.1 h₁ h₂)
    have hh := (translated_plan_optimal_iff hn hv hg hm ha hp).mpr
      ((translated_fibres_iff a g ρ).mpr hgrad)
    have he : ρ.map (planOffset a) = (bodyDiagonal K).map (planOffset a) :=
      hu.unique ⟨hp,hh⟩ hdiag
    change ρ = bodyDiagonal K
    calc
      _ = (ρ.map (planOffset a)).map (planOffset (-a)) := (planOffset_inverse _ _).symm
      _ = _ := by rw [he,planOffset_inverse]
  intro h
  refine ⟨(bodyDiagonal K).map (planOffset a),hdiag,?_⟩
  rintro π ⟨hπ,hopt⟩
  let ρ := π.map (planOffset (-a))
  have hf : ρ.map (planOffset a) = π := by simpa only [neg_neg] using planOffset_inverse (-a) π
  have hc := translate_plan_back hm.1.1.measurableSet ha hπ
  have hgrad := (translated_plan_optimal_iff hn hv hg hm ha hπ).mp hopt
  have he : ρ = bodyDiagonal K := h ρ hc.2.1 hc.2.2
    ((translated_fibres_iff a g ρ).mp (by rwa [hf]))
  rw [← he,hf]

end Crossing.Contact
end
