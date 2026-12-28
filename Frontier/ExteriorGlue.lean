import Frontier.ExteriorAlgebra
import Frontier.CenteredSplit

/-! The bounded remainder compensates both marginals. The tail gain uses
the actual target barycenter, even for very large translations. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v a L R m : ℝ}

theorem exterior_comparison (hk : Model.body K) (hg : ConvexOn ℝ univ g)
    (hp : Continuous (gradient g))
    (hb : ∀ u, (∫ x in K, inner ℝ (gradient g x) u) = 0)
    (ha : ∀ u, a * ‖u‖ ≤ ∫ x in K, |inner ℝ (gradient g x) u|)
    (he : MeasurableSet E) (hi : IntegrableOn id E) (hv : 0 < v) (hvk : volume.real K = v)
    (hvol : volume E = volume K) (t : Model.X n)
    (hl : ∀ x ∈ K, ‖gradient g x‖ ≤ L) (hr : ∀ x ∈ K, ‖x‖ ≤ R) :
    let C := E ∩ ((fun x => x+t) '' K)
    let D := E \ C
    v*v*(a / 2) * (∫ y in D, ‖y - Model.center E‖) +
      v*v*(volume.real C*(Model.correlation g K K - 2*(L*R)*volume.real D)) ≤
      v*v*(v + volume.real D) * Model.correlation g K E := by
  intro C D
  let A := K ∩ (fun x => x+t) ⁻¹' E
  let B := K \ A
  obtain ⟨hA,hB,hC,hD,hpush,hAC,hBD,hAB,hCD,_⟩ := translated_overlap_split hk he hvol t
  have hK : volume K ≠ ⊤ := hk.1.measure_ne_top
  have hK₀ : volume K ≠ 0 := (measure_pos_of_nonempty_interior volume hk.2.2).ne'
  have hE := hvol.trans_ne hK
  have hd : D ⊆ E := sdiff_subset
  have hc : C ⊆ E := inter_subset_left
  have hdc : volume D ≠ ⊤ := ne_top_of_le_ne_top hE (measure_mono hd)
  have hcc : volume C ≠ ⊤ := ne_top_of_le_ne_top hE (measure_mono hc)
  have hcd : volume C + volume D = volume K := by
    have hu := congrArg (fun ν : Measure (Model.X n) => ν univ) hCD
    simpa only [Measure.add_apply,restrict_apply_univ,hvol] using hu
  let _ : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hcc
  obtain ⟨η,hη,hη',hg₁⟩ := exterior_exchange hk.1 hp hb ha hi hv hvk hvol hd
  let W := fun x : Model.X n => (x,x+t)
  have hw : Measurable W := measurable_id.prodMk (measurable_id.add measurable_const)
  let γ := (volume.restrict A).map W
  have hγ : γ.map Prod.fst = volume.restrict A :=
    (Measure.map_map measurable_fst hw).trans Measure.map_id
  have hγ' : γ.map Prod.snd = volume.restrict C :=
    (Measure.map_map measurable_snd hw).trans hpush
  obtain ⟨h₁,h₂⟩ := exchange_fill_marginals hAB hCD ((restrict_apply_univ B).trans hBD)
    (restrict_apply_univ C) hcd hγ hγ' hη hη'
  have hs : volume K * volume K * (volume K + volume D) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK₀ hK₀) (by simp [hK₀])
  have ht : volume K * volume K ≠ ⊤ := ENNReal.mul_ne_top hK hK
  obtain ⟨hI,hbound⟩ := scaled_correlation hk.1 hg he hi hs
    (ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨hK,hdc⟩)) h₁ h₂
  let π := volume C • γ + (volume.restrict B).prod (volume.restrict C)
  let F := fun z : Model.X n × Model.X n => inner ℝ (gradient g z.1) z.2
  change Integrable F (η + (volume K * volume K) • π) at hI
  obtain ⟨hI₁,hI₂⟩ := integrable_add_measure.mp hI
  have hI' := (integrable_smul_measure (mul_ne_zero hK₀ hK₀) ht).mp hI₂
  have hlow := overlap_block_lower hk.1 hp hb hB hC (show B ⊆ K from sdiff_subset)
    (show C ⊆ (fun x => x+t) '' K from inter_subset_right) hAB hl hr hI'
  rw [← correlation_self_eq hg hk.1,measureReal_def (s := B),hBD] at hlow
  rw [show (volume K * volume K * (volume K + volume D)).toReal =
      v*v*(v+volume.real D) by
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add hK hdc,
      show (volume K).toReal = v from hvk]; rfl] at hbound
  refine le_trans ?_ hbound
  change _ ≤ ∫ z, F z ∂(η + (volume K * volume K) • π)
  rw [integral_add_measure hI₁ hI₂,integral_smul_measure,ENNReal.toReal_mul,
    show (volume K).toReal = v from hvk,smul_eq_mul]
  exact add_le_add (hg₁ hI₁) (mul_le_mul_of_nonneg_left hlow (by positivity))

end Crossing.Contact
end
