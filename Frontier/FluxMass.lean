import Frontier.OrientedPerimeter
import Frontier.BVSandwich

/-! Local tests and the first marginal of the oriented measure. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E K O : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {V : Model.X n → Model.X n}

theorem FluxBoundary.local_pair (hs : FluxBoundary E σ)
    (he : Model.finitePerimeter E) (hK : MeasurableSet K)
    (hV : ContDiff ℝ 1 V) (hi : IntegrableOn (traceDiv V) E)
    (hb : ∀ x, ‖V x‖ ≤ 1) (hz : ∀ x ∈ K, V x = 0) :
    (σ.map Prod.fst).real K + (∫ y in E, traceDiv V y) ≤ (Model.perimeter E).toReal := by
  let k := K.indicator (fun _ => (1:ℝ))
  have hk : Measurable k := measurable_const.indicator hK
  have hk₁ (y) : |k y| ≤ 1 := by
    unfold k
    by_cases h : y ∈ K <;> simp [h]
  have hx (y ν : Model.X n) (hν : ‖ν‖ = 1) : k y + inner ℝ ν (V y) ≤ 1 := by
    by_cases hy : y ∈ K
    · simp [k,hy,hz y hy]
    simp only [k,indicator_of_notMem hy,zero_add]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (by rw [hν,one_mul]; exact hb y))
  have h := hs.pairing he hV hi hb hk hk₁ hx
  rw [one_mul,← integral_map measurable_fst.aemeasurable hk.aestronglyMeasurable] at h
  rw [show (σ.map Prod.fst).real K = ∫ x, k x ∂σ.map Prod.fst from
    (integral_indicator_one hK).symm]
  exact h

theorem FluxBoundary.perimeterIn_le (hs : FluxBoundary E σ)
    (he : Model.finitePerimeter E) (hO : MeasurableSet O) :
    Model.perimeterIn E O ≤ (σ.map Prod.fst) O := by
  let : IsFiniteMeasure σ := ⟨hs.mass.trans_lt he.2⟩
  refine iSup_le fun V => iSup_le fun ht => ?_
  have hv : V ∈ fluxFields E := compact_flux_field E
    ⟨ht.1,ht.2.1,subset_univ _,ht.2.2.2⟩
  have h := hs.local_pair he hO.compl ht.1 hv.2.2 ht.2.2.2 (by
    intro y hy
    by_contra h
    exact hy (ht.2.2.1 (subset_closure (show y ∈ Function.support V from h))))
  have hm : (σ.map Prod.fst).real univ = (Model.perimeter E).toReal := by
    rw [Measure.real,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,hs.mass]
  rw [measureReal_compl hO,hm] at h
  simp only [divField_eq_traceDiv]
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  change _ ≤ (σ.map Prod.fst).real O
  linarith only [h]

end Crossing.Contact
end
