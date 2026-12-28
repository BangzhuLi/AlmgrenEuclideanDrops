import Frontier.PerimeterCalibration
import Frontier.PerimeterTranslation
import Frontier.PerimeterLSC

/-! A linear one-sided perimeter bound uniform over all translates
of a convex minimizer. No regularity or boundedness of the competitor
is needed. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff ENNReal NNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}


private theorem perimeter_integral_gap {f : Model.X n → ℝ}
    (hf : Integrable f) {A : ℝ} (ha : ∀ x, ‖f x‖ ≤ A)
    (hK : MeasurableSet K) (hE : MeasurableSet E)
    (hk : volume K ≠ ⊤) (he : volume E ≠ ⊤) :
    (∫ x in K, f x) - (∫ x in E, f x) ≤ A * volume.real (symmDiff E K) := by
  let S := symmDiff E K
  have hs : MeasurableSet S := hE.symmDiff hK
  have hfin : volume S ≠ ⊤ := by
    have hsub : S ⊆ E ∪ K := by
      intro x hx
      change x ∈ symmDiff E K at hx
      rw [Set.mem_symmDiff] at hx
      exact hx.imp (fun h => h.1) (fun h => h.1)
    exact (lt_of_le_of_lt (measure_mono hsub)
      ((measure_union_le E K).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr he,
        lt_top_iff_ne_top.mpr hk⟩))).ne
  have hi : Integrable (S.indicator (fun _ => A)) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hfin)
  have h : ∀ x, ‖K.indicator f x - E.indicator f x‖ ≤ S.indicator (fun _ => A) x := by
    intro x
    have hax : |f x| ≤ A := by simpa only [Real.norm_eq_abs] using ha x
    by_cases hK' : x ∈ K <;> by_cases hE' : x ∈ E <;>
      simp [S,Set.indicator,Set.mem_symmDiff,hK',hE',hax]
  rw [← integral_indicator hK,← integral_indicator hE,
    ← integral_sub (hf.indicator hK) (hf.indicator hE)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall h)).trans_eq ?_
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_comm]

/-- A translated test has the same flux on the translated body and
the same divergence bound everywhere. -/
theorem perimeter_l1_of_test (hk : MeasurableSet K) (hk' : volume K ≠ ⊤)
    {W : Model.X n → Model.X n} (hw : Model.test W univ)
    (heq : (Model.perimeter K).toReal = ∫ x in K, Model.divField W x) :
    ∃ A : ℝ, 0 < A ∧ ∀ E : Set (Model.X n), Model.finitePerimeter E → volume E ≠ ⊤ →
      ∀ t : Model.X n, (Model.perimeter K).toReal ≤ (Model.perimeter E).toReal +
        A * volume.real (symmDiff E ((fun x => x+t) '' K)) := by
  let T := fun D : Model.X n →L[ℝ] Model.X n =>
    ∑ i : Fin n, (D (EuclideanSpace.single i 1)) i
  have hzero : T 0 = 0 := by simp [T]
  have hs : HasCompactSupport (Model.divField W) := by
    change HasCompactSupport (T ∘ fderiv ℝ W)
    exact (hw.2.1.fderiv ℝ).comp_left hzero
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous (continuous_test_div hw)
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro E hE he t
  let Y := fun y => W (y + -t)
  have hY : Model.test Y univ :=
    ⟨hw.1.comp (contDiff_id.add contDiff_const),
      hw.2.1.comp_homeomorph (Homeomorph.addRight (-t)),subset_univ _,fun _ => hw.2.2.2 _⟩
  have hD (y) : Model.divField Y y = Model.divField W (y + -t) := by
    simp only [Y,Model.divField,fderiv_comp_add_right]
  have hbound (y) : ‖Model.divField Y y‖ ≤ max B 1 := by
    rw [hD]
    exact (hB _).trans (le_max_left _ _)
  let S := (fun x => x + t) '' K
  have hme : MeasurableEmbedding (fun x => x + t) :=
    (MeasurableEquiv.addRight t).measurableEmbedding
  have hS : MeasurableSet S := hme.measurableSet_image' hk
  have hmp := measurePreserving_add_right volume t
  have hS' : volume S ≠ ⊤ := by
    rw [← hmp.measure_preimage hS.nullMeasurableSet]
    unfold S
    rw [preimage_image_eq _ hme.injective]
    exact hk'
  have hflux : (∫ y in S, Model.divField Y y) = (Model.perimeter K).toReal := by
    unfold S
    rw [hmp.setIntegral_image_emb hme,heq]
    simp only [hD,add_neg_cancel_right]
  have hcomp : (∫ y in E, Model.divField Y y) ≤ (Model.perimeter E).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hE.2.ne]
    exact le_iSup_of_le Y (le_iSup_of_le hY le_rfl)
  have h := perimeter_integral_gap (integrable_divField_test hY) hbound hS hE.1 hS' he
  rw [hflux] at h
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add hcomp le_rfl)

theorem convex_min_perimeter_l1 (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) :
    ∃ A : ℝ, 0 < A ∧ ∀ E : Set (Model.X n), Model.adm v E →
      ∀ t : Model.X n, (Model.perimeter K).toReal ≤ (Model.perimeter E).toReal +
        A * volume.real (symmDiff E ((fun x => x+t) '' K)) := by
  obtain ⟨W,hw,heq⟩ := convex_min_perimeter_attained hn hv hg hm
  obtain ⟨A,hA,h⟩ := perimeter_l1_of_test hm.1.1.measurableSet hm.1.1.measure_lt_top.ne hw heq
  exact ⟨A,hA,fun E hE => h E hE.2.1 (by rw [hE.2.2]; exact ENNReal.ofReal_ne_top)⟩

end Crossing.Contact
end
