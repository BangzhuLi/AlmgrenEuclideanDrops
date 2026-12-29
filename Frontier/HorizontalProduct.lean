module

public import Frontier.HorizontalMarginal
public import Frontier.InteriorTestExtension

@[expose] public section

/-! Interior constancy and control of the first marginal imply factorization. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)}
  {μ : Measure (Model.X n × Model.X n)} [IsFiniteMeasure μ]

theorem horizontal_product_integrals (hk : Model.body K)
    (hm : μ.fst ≤ volume.restrict K)
    (he : ∀ a : Model.X n → ℝ, Continuous a → HasCompactSupport a →
      HorizontalConstant μ a (interior K)) :
    ∃ ξ : Measure (Model.X n), IsFiniteMeasure ξ ∧
      ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
        Continuous g → HasCompactSupport g →
        (∫ p, f p.1 * g p.2 ∂μ) = (∫ x in K, f x) * ∫ z, g z ∂ξ := by
  obtain ⟨ξ,hξ,h⟩ := exists_horizontal_marginal μ isOpen_interior hk.2.1.interior hk.2.2
  refine ⟨ξ,hξ,?_⟩
  intro f g hf hfs hg hgs
  refine Eq.trans ?_ (weighted_marginal_test_extension hk hm hg hgs
    (h g hg hgs (he g hg hgs)) f hf hfs)
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem horizontal_product_limit {A : ℕ → Set (Model.X n)}
    {T : ℕ → Model.X n → Model.X n} (hk : Model.body K)
    (hm : μ.fst ≤ volume.restrict K)
    (he : ∀ a : Model.X n → ℝ, Continuous a → HasCompactSupport a →
      HorizontalConstant μ a (interior K))
    (hl : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) atTop (𝓝 (∫ p, G p ∂μ))) :
    ∃ ξ : Measure (Model.X n), IsFiniteMeasure ξ ∧
      ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
        Continuous g → HasCompactSupport g →
        Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) atTop
          (𝓝 ((∫ x in K, f x) * ∫ z, g z ∂ξ)) := by
  obtain ⟨ξ,hξ,h⟩ := horizontal_product_integrals hk hm he
  refine ⟨ξ,hξ,?_⟩
  intro f g hf hfc hg hgc
  rw [← h f g hf hfc hg hgc]
  refine hl (fun z => f z.1 * g z.2) (by fun_prop) ?_
  apply HasCompactSupport.intro (hfc.isCompact.prod hgc.isCompact)
  rintro ⟨x,y⟩ hz
  by_cases hx : x ∈ tsupport f
  · have hy : y ∉ tsupport g := fun h' => hz ⟨hx,h'⟩
    simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
  · simp [(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]

end Crossing.Contact
end
