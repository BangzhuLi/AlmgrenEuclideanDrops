module

public import Frontier.HorizontalProduct
public import Frontier.HorizontalRate
public import Frontier.VagueSource
public import Frontier.AlignedPassage

@[expose] public section

/-! Recover mass without assuming tightness of the displacement variables.
The interior estimate is explicit. No hypothesis of convergence to
a product measure or translation is imposed. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K D : Set (Model.X n)} {A E : ℕ → Set (Model.X n)}
  {Y : ℕ → Model.X n → Model.X n} {δ : ℕ → ℝ} {m P : ℝ}

theorem InteriorDisplacementRate.alignment (he : InteriorDisplacementRate A Y δ (interior K))
    (hδ : Tendsto δ atTop (𝓝 0)) (hn : 1 ≤ n) (hk : Model.body K)
    (hv : volume K = ENNReal.ofReal m) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (hm : ∀ j, MeasurableSet (A j))
    (hs : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (A j) K ∩ S)) atTop (𝓝 0))
    (ht : ∀ j, AEMeasurable (Y j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (Y j) = volume.restrict (E j))
    (hE : ∀ j, Model.adm m (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ P) :
    ∃ (k : ℕ → ℕ) (b : ℕ → Model.X n) (u : Model.X n), StrictMono k ∧
      (∀ j, b j ∈ E (k j)) ∧
      DisplacementProductLimit (A ∘ k) (fun j x => Y (k j) x - b j) atTop K u ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -b j) '' E (k j))
        ((fun x => x+u) '' K))) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in A (k j), min 1 (‖Y (k j) x - b j - x - u‖^2))
        atTop (𝓝 0) := by
  obtain ⟨b,r,c,_,hc,hb⟩ := bv_recenter hE hpE
  let F := fun j => (fun x => x + -b j) '' E j
  let T := fun j x => Y j x - b j
  have ht' (j) : AEMeasurable (T j) (volume.restrict (A j)) :=
    (ht j).sub aemeasurable_const
  have hp' (j) : (volume.restrict (A j)).map (T j) = volume.restrict (F j) := by
    have hq : Measurable (fun x => x + -b j) := measurable_id.add_const _
    rw [show T j = (fun x => x + -b j) ∘ Y j from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hq.aemeasurable (ht j),hp j]
    exact volume_restrict_translation (hE j).2.1.1 _
  have ha' (j) : volume (A j) = volume K := by
    have h := congrArg (fun ν : Measure (Model.X n) => ν univ) (hp j)
    simpa only [map_apply_of_aemeasurable (ht j) MeasurableSet.univ,preimage_univ,
      restrict_apply_univ,(hE j).2.2,hv] using h
  obtain ⟨k,μ,hk',hμ,_,hfst,hl⟩ := exists_source_displacement_vague_limit
    hk.1.measure_lt_top.ne ha' ht' hm hk.1.measurableSet hs
  have hz : ∀ {g : Model.X n → ℝ}, Continuous g → HasCompactSupport g →
      HorizontalConstant μ g (interior K) := fun {_} => (he.subseq hk'.tendsto_atTop).horizontalConstant (hδ.comp hk'.tendsto_atTop)
    isOpen_interior (b ∘ k) (μ := μ) hl
  obtain ⟨ξ,hξ,hj⟩ := horizontal_product_limit (A := A ∘ k) (T := T ∘ k)
    hk hfst (fun _ => hz) hl
  obtain ⟨u,_,hlim,hset,hcost⟩ := alignment_from_products (μ := ξ)
    (A := A ∘ k) (T := T ∘ k) (E := F ∘ k) hn hk hd (fun j => ha (k j))
    (fun j => ht' (k j)) (fun j => hp' (k j)) (fun j => (hb (k j)).2.1)
    (fun j => (hb (k j)).2.2.1) hc (fun j => (hb (k j)).2.2.2) hv hj
  exact ⟨k,b ∘ k,u,hk',fun j => (hb (k j)).1,hlim,hset,hcost⟩

end Crossing.Contact
end
