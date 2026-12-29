module

public import Frontier.MaxCoupling

@[expose] public section

/-! Choose total measurable representatives on the prescribed sets,
retaining the plan and both inverse identities modulo null sets. -/
open Set Filter MeasureTheory
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {π : Measure (Model.X n × Model.X n)}

theorem maps_of_coupling_graphs (hk : MeasurableSet K) (he : MeasurableSet E)
    (hk₀ : K.Nonempty) (he₀ : E.Nonempty) (hπ : Model.coupling K E π)
    (hgraph : ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
      ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1) :
    ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
      MapsTo T K E ∧ MapsTo S E K ∧
      (volume.restrict K).map T = volume.restrict E ∧
      (volume.restrict E).map S = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, S (T x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, T (S y) = y) ∧
      (volume.restrict K).map (fun x => (x,T x)) = π := by
  classical
  obtain ⟨x₀,hx₀⟩ := hk₀
  obtain ⟨y₀,hy₀⟩ := he₀
  obtain ⟨U,V,hU,hV,hUV⟩ := hgraph
  let T := (E.piecewise id (fun _ => y₀)) ∘ U
  let S := (K.piecewise id (fun _ => x₀)) ∘ V
  have hT : Measurable T := (measurable_id.piecewise he measurable_const).comp hU
  have hS : Measurable S := (measurable_id.piecewise hk measurable_const).comp hV
  have hTS : ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1 := by
    filter_upwards [hUV,coupling_ae_product hk he hπ] with z hz hmem
    simp [T,S,hz.1,hz.2,Set.piecewise,hmem.1,hmem.2]
  refine ⟨T,S,hT,hS,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x _
    by_cases he' : U x ∈ E <;> simp [T,Set.piecewise,he',hy₀]
  · intro y _
    by_cases hk' : V y ∈ K <;> simp [S,Set.piecewise,hk',hx₀]
  · rw [← hπ.2.1, ← hπ.2.2, Measure.map_map hT measurable_fst]
    exact Measure.map_congr (hTS.mono fun _ hz => hz.1)
  · rw [← hπ.2.1, ← hπ.2.2, Measure.map_map hS measurable_snd]
    exact Measure.map_congr (hTS.mono fun _ hz => hz.2)
  · rw [← hπ.2.1]
    refine (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (hS.comp hT) measurable_id)).mpr ?_
    exact hTS.mono fun z hz => (congrArg S hz.1).trans hz.2
  · rw [← hπ.2.2]
    refine (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hT.comp hS) measurable_id)).mpr ?_
    exact hTS.mono fun z hz => (congrArg T hz.2).trans hz.1
  · rw [← hπ.2.1,Measure.map_map (show Measurable (fun x => (x,T x)) from measurable_id.prodMk hT) measurable_fst]
    refine Eq.trans (Measure.map_congr (show _ =ᵐ[π] id from ?_)) Measure.map_id
    exact hTS.mono fun z hz => Prod.ext rfl hz.1

end Crossing.Contact
end
