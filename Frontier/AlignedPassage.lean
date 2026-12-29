module

public import Frontier.BVCompactness
public import Frontier.DisplacementMass
public import Frontier.AlignedLimit

@[expose] public section

/-! A positive local mass bound suffices to identify the product limit.
Only the product test convergence is imposed, with a locally finite
displacement marginal. There is no tightness or local convergence hypothesis. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K D : Set (Model.X n)}
  {A E : ℕ → Set (Model.X n)} {T : ℕ → Model.X n → Model.X n}
  {μ : Measure (Model.X n)} {m P r c : ℝ}

/-- Identify the shift from one local BV limit. Recover convergence for the whole sequence. -/
theorem alignment_from_products [IsLocallyFiniteMeasure μ] (hn : 1 ≤ n)
    (hk : Model.body K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (he : ∀ j, Model.adm m (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ P)
    (hc : 0 < c) (hb : ∀ j, c ≤ volume.real (E j ∩ ball 0 r))
    (hv : volume K = ENNReal.ofReal m)
    (hj : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) atTop
        (𝓝 ((∫ x in K, f x) * ∫ u, g u ∂μ))) :
    ∃ u, μ = Measure.dirac u ∧ DisplacementProductLimit A T atTop K u ∧
      Tendsto (fun j => volume (symmDiff (E j) ((fun x => x+u) '' K))) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in A j, min 1 (‖T j x - x - u‖^2)) atTop (𝓝 0) := by
  obtain ⟨s,hs,hC⟩ := bv_local_cauchy he hpE
  obtain ⟨q,F,hq,hF,hpos,_,hae,_⟩ :=
    bv_local_subsequence_pos hC (fun j => (he (s j)).2.1.1) hc (fun j => hb (s j))
  let w := s ∘ q
  have hw : Tendsto w atTop atTop := (hs.comp hq).tendsto_atTop
  have hv' (j : ℕ) : volume (E j) = volume K := (he j).2.2.trans hv.symm
  have hkpos : 0 < volume.real K := by
    rw [measureReal_def,hv,ENNReal.toReal_ofReal (he 0).1.le]
    exact (he 0).1
  have hs' (j : ℕ) : volume (A j) = volume K := by
    have h := congrArg (fun ν : Measure (Model.X n) => ν univ) (hp j)
    simp only [Measure.map_apply_of_aemeasurable (ht j) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
    exact h.trans (hv' j)
  have hm (j : ℕ) : MeasurableSet (E (w j)) := (he (w j)).2.1.1
  obtain ⟨u,hu,_,_,_⟩ := aligned_cost_of_local_products
    (A := A ∘ w) (E := E ∘ w) (T := T ∘ w) (μ := μ)
    hk.1 hd (fun j => ha (w j)) (fun j => ht (w j)) (fun j => hp (w j)) hm hF
    (fun S hS => local_sdiff_of_eventual hm hF hae S hS.measure_ne_top)
    (fun f g cf sf cg sg => (hj f g cf sf cg sg).comp hw) hkpos hpos (fun j => hs' (w j))
  have hlim : DisplacementProductLimit A T atTop K u := by
    intro f g cf sf cg sg
    have h := hj f g cf sf cg sg
    rw [hu,integral_dirac,← integral_mul_const] at h
    exact h
  exact ⟨u,hu,hlim,hlim.target_tendsto hn hk (fun j => (he j).2.1.1) hv' ht hp,
    hlim.trunc_tendsto hk.1 hs' ht⟩

end Crossing.Contact
end
