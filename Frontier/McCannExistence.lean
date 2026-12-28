import Frontier.CyclicUnbounded
import Frontier.PlanDeficit

/-! Existence of the true McCann pair and deficit at scale zero.
The construction of the pair has no moment requirements. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian LiMath.Analysis
variable {n : ℕ} {K E : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}

/-- No boundedness or moment on the target, and no a priori plan. -/
theorem exists_zero_scale_pair (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (he : MeasurableSet E) (hv : volume E = volume K) :
    ∃ φ H U, ZeroScalePair K E (slope (envelope K) u 0) φ H U := by
  let p := slope (envelope K) u 0
  let ν := (volume.restrict K).map p
  let σ := volume.restrict E
  have hp : AEMeasurable p (volume.restrict K) := (interior_slope_geometry hn hk hu hl).2.1
  have hm : ν univ = volume K := by
    unfold ν
    rw [Measure.map_apply_of_aemeasurable hp MeasurableSet.univ,preimage_univ,restrict_apply_univ]
  have hσ : σ univ = volume K := by
    unfold σ
    rw [restrict_apply_univ,hv]
  let : IsFiniteMeasure ν := ⟨hm.trans_lt hk.1.measure_lt_top⟩
  let : IsFiniteMeasure σ := ⟨hσ.trans_lt hk.1.measure_lt_top⟩
  have hpos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hk.2.2).trans_le (measure_mono interior_subset)
  obtain ⟨π,Γ,h₁,h₂,hcy,hπ⟩ := Crossing.OT.finite_cyclic_unbounded
    (hm.trans hσ.symm) (hm.trans_ne hpos.ne')
  obtain ⟨φ,H,U,h,_,_⟩ := zero_scale_pair_of_plan hn hk hu hl hc he h₁ h₂ hcy hπ
  exact ⟨φ,H,U,h⟩

variable {a : ℝ} {N : Model.X n → Model.X n} {g : Model.X n → ℝ}

theorem exists_zero_scale_deficit (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g)
    (he : Model.finitePerimeter E) (hv : volume E = volume K)
    (hE : IntegrableOn id E volume) :
    let p := slope (envelope K) u 0
    let b := fun x => (radius (envelope K) u x)⁻¹
    ∃ φ H U, ZeroScalePair K E p φ H U ∧
      IntegrableOn (weightedInverseTrace p H b) K volume ∧
      0 ≤ inverseLoss E (dualValue φ) U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
      0 ≤ reducedInverseDeficit K E p (dualValue φ) H U b ∧
      reducedInverseDeficit K E p (dualValue φ) H U b ≤ graphDeficit g K E (gradient φ ∘ p) := by
  intro p b
  obtain ⟨φ,H,U,h⟩ := exists_zero_scale_pair hn hk hu hl hc he.1 hv
  exact ⟨φ,H,U,h,zero_scale_paired_deficit_of_moment hn hk hu hl hc hN ho hlaw hg hg'
    he (hv.trans_ne hk.1.measure_lt_top.ne) h.convex hE h.inverse_hessian h.forward_field
    h.forward_hessian h.push h.left⟩

end Crossing.Contact
end
