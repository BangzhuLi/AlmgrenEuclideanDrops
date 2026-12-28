import Frontier.ExchangeGain
import Frontier.ExchangeSelect

/-! Integrating the better of two scores gains at least a fixed
multiple of the distance from the target barycenter. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E D : Set (Model.X n)} {p : Model.X n → Model.X n} {a v : ℝ}

theorem exterior_exchange (hk : IsCompact K) (hp : Continuous p)
    (hb : ∀ u, (∫ x in K, inner ℝ (p x) u) = 0)
    (ha : ∀ u, a * ‖u‖ ≤ ∫ x in K, |inner ℝ (p x) u|)
    (he : IntegrableOn id E) (hv : 0 < v) (hvk : volume.real K = v)
    (hvol : volume E = volume K) (hd : D ⊆ E) :
    ∃ π : Measure (Model.X n × Model.X n),
      π.map Prod.fst = (volume K * volume K * (volume D + volume D)) • volume.restrict K ∧
      π.map Prod.snd = (volume K * volume K) •
        (volume K • volume.restrict D + volume D • volume.restrict E) ∧
      (Integrable (fun z => inner ℝ (p z.1) z.2) π →
        v * v * (a / 2) * (∫ y in D, ‖y - Model.center E‖) ≤
          ∫ z, inner ℝ (p z.1) z.2 ∂π) := by
  let μ := volume.restrict K
  let ν := volume.restrict E
  let δ := volume.restrict D
  have hM : μ univ = volume K := restrict_apply_univ K
  have hN : ν univ = volume K := (restrict_apply_univ E).trans hvol
  have hD : δ univ = volume D := restrict_apply_univ D
  have hK : volume K ≠ 0 := by
    intro hz
    simp [measureReal_def,hz] at hvk
    exact hv.ne hvk
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hk.measure_ne_top
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (hvol.trans_ne hk.measure_ne_top)
  let _ : IsFiniteMeasure δ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (hvol.trans_ne hk.measure_ne_top) (measure_mono hd))
  obtain ⟨f,g,hf,hg,hs,hmax⟩ := exchange_select hp
  obtain ⟨h₁,h₂⟩ := exchange_marginals hM hN hD hf hg hs
  refine ⟨_,h₁,h₂,?_⟩
  intro hi
  obtain ⟨hI,heq⟩ := exchange_integral (μ := μ) (ν := ν) (δ := δ) hp hb hf hmax
    (hM.trans_ne hK) hi
  have hiD : Integrable (fun y => ‖y - Model.center E‖) δ :=
    ((show Integrable id δ from he.mono_set hd).sub (integrable_const _)).norm
  have hle := integral_mono_ae
    (((hiD.const_mul a).div_const 2).const_mul v) hI.integral_prod_left
    (hI.prod_right_ae.mono fun y hy =>
      integrated_score_choice hk hp hb ha he hv
        (show volume.real E = v by rw [measureReal_def,hvol]; exact hvk) y hy)
  rw [integral_const_mul,integral_div,integral_const_mul] at hle
  rw [heq,hM,show (volume K).toReal = v from hvk,integral_prod _ hI]
  convert mul_le_mul_of_nonneg_left hle hv.le using 1
  ring

end Crossing.Contact
end
