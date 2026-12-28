import Frontier.ExteriorPair

/-! Complete the exchanged tail by the translated overlap and the product of
the missing source with the common target. No division by the missing mass. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [MeasurableSpace X] {v m c : ℝ≥0∞}
  {μ ν μA μB νC νD : Measure X} {η γ : Measure (X × X)}

def exchangeFill (v c : ℝ≥0∞) (η γ : Measure (X × X)) (μB νC : Measure X) :=
  η + (v*v) • (c • γ + μB.prod νC)

theorem exchange_fill_marginals [IsFiniteMeasure νC]
    (hAB : μA + μB = μ) (hCD : νC + νD = ν)
    (hB : μB univ = m) (hC : νC univ = c) (hcm : c + m = v)
    (hγ : γ.map Prod.fst = μA) (hγ' : γ.map Prod.snd = νC)
    (hη : η.map Prod.fst = (v*v*(m+m)) • μ)
    (hη' : η.map Prod.snd = (v*v) • (v • νD + m • ν)) :
    (exchangeFill v c η γ μB νC).map Prod.fst = (v*v*(v+m)) • μ ∧
    (exchangeFill v c η γ μB νC).map Prod.snd = (v*v*(v+m)) • ν := by
  unfold exchangeFill
  constructor
  · rw [Measure.map_add _ _ measurable_fst,hη,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
      hγ,Measure.map_fst_prod,hC,← smul_add,hAB,smul_smul,← add_smul]
    congr 1
    rw [← hcm]
    ring
  · rw [Measure.map_add _ _ measurable_snd,hη',Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,
      hγ',Measure.map_snd_prod,hB,← add_smul,hcm,← smul_add,← smul_smul (v*v) (v+m)]
    have h : v • νD + m • ν + v • νC = (v+m) • ν := by
      rw [add_right_comm,← smul_add,add_comm νD,hCD,add_smul]
    rw [h]

end Crossing.Contact
end
