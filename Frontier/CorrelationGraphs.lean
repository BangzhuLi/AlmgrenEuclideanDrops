module

public import Frontier.CorrelationPush
public import Frontier.LipschitzInverse
public import Frontier.SourceAC
public import Frontier.GraphCoupling

@[expose] public section

/-! Maximizers of the regularized correlation are invertible modulo
null sets for general equal-volume Borel competitors. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.OT
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n → Model.X n}
    {π : Measure (Model.X n × Model.X n)} {g : Model.X n → ℝ} {c : ℝ}

theorem lifted_correlation_graphs (hk : MeasurableSet K)
    (hπ : Model.coupling K E π) (hp : Measurable p)
    (hs : ∀ x ∈ K, ∀ y ∈ K, g x + inner ℝ (p x) (y - x) ≤ g y)
    (hc : 0 < c)
    (hi : Integrable (fun z => inner ℝ (p z.1 + c • z.1) z.2) π)
    (hmax : ∀ ρ, Model.coupling K E ρ →
      (∫ z, inner ℝ (p z.1 + c • z.1) z.2 ∂ρ) ≤
        ∫ z, inner ℝ (p z.1 + c • z.1) z.2 ∂π) :
    ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
      ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1 := by
  let q := fun x => p x + c • x
  have hq : Measurable q := hp.add (show Continuous (fun x : Model.X n => c • x) by fun_prop).measurable
  have ha := Jacobian.slope_antilipschitz hs hc
  have hac : (volume.restrict K).map q ≪ volume :=
    LiMath.Measure.Source.source_ac_of_antilipschitz hk hq.aemeasurable ha
  obtain ⟨r,hr,hrq⟩ := exists_supported_slope_inverse hc hs
  have hleft : ∀ᵐ x ∂π.map Prod.fst, r (q x) = x := by
    rw [hπ.2.1]
    exact (ae_restrict_mem hk).mono fun _ hx => hrq hx
  have h₀ := liftFirst_maps π hq
  have := hπ.1
  have hopt : DotOptimal (π.map (liftFirst q)) := by
    refine dotOptimal_of_lift hq hr.continuous.measurable hleft hi ?_
    intro ρ hx hy
    have hm : IsFiniteMeasure ρ := by
      constructor
      have hu := congrArg (fun μ : Measure (Model.X n) => μ univ) hx
      rw [Measure.map_apply measurable_fst MeasurableSet.univ,
        Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hu
      exact hu.trans_lt (measure_lt_top π _)
    exact hmax ρ ⟨hm,hx.trans hπ.2.1,hy.trans hπ.2.2⟩
  obtain ⟨T,S,hT,hS,hg⟩ := hopt.graphs volume
    (by rw [h₀.2.1,hπ.2.1]; exact hac)
    (by rw [h₀.2.2,hπ.2.2]; exact Measure.absolutelyContinuous_of_le restrict_le_self)
  refine ⟨T ∘ q,r ∘ S,hT.comp hq,hr.continuous.measurable.comp hS,?_⟩
  filter_upwards [ae_of_ae_map h₀.1.aemeasurable hg,
    ae_of_ae_map measurable_fst.aemeasurable hleft] with z hz hzz
  exact ⟨hz.1,(congrArg r hz.2).trans hzz⟩

end Crossing.Contact
end
