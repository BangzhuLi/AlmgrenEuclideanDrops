import Frontier.VaryingDeficit
import Frontier.GraphCoupling

/-! The exact graph expression D(Y) of Paper I, defined on the source
with its unnormalized volume. The map may be defined only a.e. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E D : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
  {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
  {Y : Model.X n → Model.X n}

/-- The paper's original signed quantity, distinct from the inverse loss. -/
def graphDeficit (g : Model.X n → ℝ) (K E : Set (Model.X n)) (Y : Model.X n → Model.X n) : ℝ :=
  (Model.perimeter E).toReal - (Model.perimeter K).toReal +
    ∫ x in K, inner ℝ (gradient g x) (Y x - x)

/-- Unnormalized graph measure for an arbitrary map on a compact source. -/
def finiteGraphPlan (hk : IsCompact K) (Y : Model.X n → Model.X n) :
    FiniteMeasure (Model.X n × Model.X n) :=
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  ⟨OT.graphPlan (volume.restrict K) Y, by unfold OT.graphPlan; infer_instance⟩

theorem finiteGraphPlan_coupling (hk : IsCompact K)
    (hy : AEMeasurable Y (volume.restrict K))
    (hpush : (volume.restrict K).map Y = volume.restrict E) :
    Model.coupling K E (finiteGraphPlan hk Y) := by
  have hm : AEMeasurable (fun x => (x,Y x)) (volume.restrict K) :=
    measurable_id.aemeasurable.prodMk hy
  refine ⟨(finiteGraphPlan hk Y).2,?_,?_⟩
  · exact (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm).trans
      Measure.map_id
  · exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm).trans hpush

/-- The plan and graph expressions for the same transport agree, even
when the potential is nonsmooth and the target is unbounded. -/
theorem planDeficit_eq_graph (hk : IsCompact K) (he : MeasurableSet E)
    (hi : IntegrableOn id E) (hg : ConvexOn ℝ univ g)
    (hy : AEMeasurable Y (volume.restrict K))
    (hpush : (volume.restrict K).map Y = volume.restrict E) :
    planDeficit g K E (finiteGraphPlan hk Y).toMeasure = graphDeficit g K E Y := by
  have hm : AEMeasurable (fun x => (x,Y x)) (volume.restrict K) :=
    measurable_id.aemeasurable.prodMk hy
  have ha := (coupling_linear_identity hg hk he hi (finiteGraphPlan_coupling hk hy hpush)).1
  unfold graphDeficit planDeficit
  exact congrArg ((Model.perimeter E).toReal - (Model.perimeter K).toReal + ·)
    (integral_map hm ha.aestronglyMeasurable)

/-- The upper-limit assertion for the actual maps of §4 follows once
their pushforwards and the moving-plan integral limit are available. -/
theorem varying_graph_deficit_limsup {T : ℕ → Model.X n → Model.X n}
    (hD : IsCompact D) (hk : Model.body K) (he : Model.finitePerimeter E)
    (hv : volume E = volume K) (hi : IntegrableOn id E) (hg : ConvexOn ℝ univ g)
    (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hs : ∀ j, IsCompact (S j)) (hsub : ∀ j, S j ⊆ D)
    (hd : Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0))
    (hp : Tendsto (fun j => Model.perimeter (S j)) atTop (𝓝 (Model.perimeter K)))
    (hy : ∀ j, AEMeasurable (T j) (volume.restrict (S j)))
    (hpush : ∀ j, (volume.restrict (S j)).map (T j) = volume.restrict E)
    (hc : ∀ (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n)),
      l.NeBot → l ≤ atTop → Tendsto (fun j => finiteGraphPlan (hs j) (T j)) l (𝓝 ν) →
      Model.coupling K E ν →
      Tendsto (fun j => ∫ z, Model.linearCost (f j) z ∂(finiteGraphPlan (hs j) (T j)).toMeasure)
        l (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure))) :
    limsup (fun j => graphDeficit (f j) (S j) E (T j)) atTop ≤ Model.gap g K E := by
  have hh := varying_deficit_limsup (π := fun j => finiteGraphPlan (hs j) (T j))
    hD hk he hv hi hg (fun j => (hs j).measurableSet) hsub hd hp
    (fun j => finiteGraphPlan_coupling (hs j) (hy j) (hpush j)) hc
  have heq (j : ℕ) := planDeficit_eq_graph (hs j) he.1 hi (hf j) (hy j) (hpush j)
  simpa only [heq] using hh

end Crossing.Contact
end
