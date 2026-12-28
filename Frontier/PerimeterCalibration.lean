import Frontier.GraphInterior
import Frontier.NormalExtension
import Frontier.BodyPerimeter

/-! A compactly supported C¹ test attaining the full perimeter. Local
representatives of the normal use only the C¹ regularity of the chart
gradient. No smooth defining function for the body is assumed. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff ENNReal NNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}

/-- The signed gradient has a global C¹ representative on the boundary.
The representative is prescribed only on the boundary. -/
theorem convex_min_normal_C1 (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) :
    ∃ N : Model.X n → Model.X n, ContDiff ℝ 1 N ∧
      ∀ x u, Outer K x u → N x = u := by
  obtain ⟨r,hr,hs⟩ := convex_min_rolling hn hv hg hm
  let G := gradient (signedSupport K)
  suffices h : ∀ p ∈ frontier K, ∃ F : Model.X n → Model.X n,
      ContDiffAt ℝ 1 F p ∧ ∀ᶠ y in 𝓝[frontier K] p, F y = G y by
    obtain ⟨N,hN,he⟩ := smooth_extension_of_local (k := 1) isClosed_frontier h
    exact ⟨N,hN,fun x u hx => (he (outer_on_frontier hx)).trans
      (signedSupport_gradient_outer hn hm.1 hr hs hx)⟩
  intro p hp
  obtain ⟨u,ho⟩ := frontier_outer hm.1.1.isClosed hm.1.2.1 hm.1.2.2 hp
  let P := chartCoordinate ho.2.1
  let Q := fun y => gradient (tangentHeight K p u) (P (y-p))
  have hP : ContDiff ℝ 1 (fun y => P (y-p)) :=
    P.contDiff.comp (contDiff_id.sub contDiff_const)
  have hQ : ContDiffAt ℝ 1 Q p := by
    have h₀ : P (p-p) ∈ ball (0 : tangentSpace u) (r/4) := by
      rw [sub_self,map_zero]; exact mem_ball_self (by positivity)
    change ContDiffAt ℝ 1 (gradient (tangentHeight K p u) ∘ fun y => P (y-p)) p
    exact ((convex_min_graph_gradient_C1 hn hv hg hm hr hs ho).contDiffAt
      (isOpen_ball.mem_nhds h₀)).comp p hP.contDiffAt
  let F := fun y => (Real.sqrt (1 + ‖Q y‖ ^ 2))⁻¹ • (u + (Q y : Model.X n))
  have hF : ContDiffAt ℝ 1 F p := by
    have hq : ContDiffAt ℝ 1 (fun y => Real.sqrt (1 + ‖Q y‖ ^ 2)) p :=
      (contDiffAt_const.add (hQ.norm_sq ℝ)).sqrt (by positivity)
    exact (hq.inv (by positivity)).smul (contDiffAt_const.add
      ((tangentSpace u).subtypeL.contDiff.contDiffAt.comp p hQ))
  refine ⟨F,hF,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds p (show 0 < r/4 by positivity))] with y hy hnear
  obtain ⟨hw,he⟩ := chartSurface_inverse hm.1 hs ho hr hy hnear
  have h := (tangentHeight_normal hn hm.1 hr hs ho hw).2.1
  rw [he] at h
  exact h.symm

/-- One compact test suffices for a body with a C¹ ambient normal. -/
theorem perimeter_attained_of_normal_C1 (hk : Model.body K)
    {N : Model.X n → Model.X n} (hN : ContDiff ℝ 1 N)
    (ho : ∀ x u, Outer K x u → N x = u) :
    ∃ W : Model.X n → Model.X n, Model.test W univ ∧
      (Model.perimeter K).toReal = ∫ x in K, Model.divField W x := by
  obtain ⟨σ,hσ,_,hflux⟩ := boundary_measure volume hk.1 hk.2.1 hk.2.2 hN ho
  obtain ⟨V,hv,hb,hfix⟩ := calibrate_normal hN
  obtain ⟨r,hr,hK⟩ := hk.1.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Model.X n) := ⟨r,r+1,hr,lt_add_one _⟩
  let W := fun x => b x • V x
  have ht : Model.test W univ := by
    refine ⟨b.contDiff.smul hv,b.hasCompactSupport.smul_right,subset_univ _,?_⟩
    intro x
    unfold W
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hb x)
  have hu (y) (hy : y ∈ skin K) : ‖N y‖ = 1 := by
    obtain ⟨u,h⟩ := hy
    rw [ho _ _ h]
    exact h.2.1
  have he (y) (hy : y ∈ skin K) : W y = N y := by
    unfold W
    have h : b y = 1 := (b.eventuallyEq_one_of_mem_ball (hK (Classical.choose_spec hy).1)).eq_of_nhds
    rw [h,one_smul,hfix y (hu y hy)]
  have hU (Y) (hY : Model.test Y univ) :
      (∫ x in K, Model.divField Y x) ≤ σ.real (skin K) := by
    simp only [divField_eq_traceDiv,hflux Y hY.1]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,← one_mul (σ.real _)]
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro y hy
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu _ hy,one_mul]
    exact hY.2.2.2 _
  have hw : (∫ x in K, Model.divField W x) = σ.real (skin K) := by
    have hs : MeasurableSet (skin K) := by
      rw [skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
      exact isClosed_frontier.measurableSet
    have hh : (fun y => inner ℝ (N y) (W y)) =ᵐ[σ.restrict (skin K)] (fun _ => (1:ℝ)) := by
      filter_upwards [ae_restrict_mem hs] with y hy
      rw [he _ hy,real_inner_self_eq_norm_sq,hu _ hy,one_pow]
    simp only [divField_eq_traceDiv,hflux W ht.1]
    rw [integral_congr_ae hh,setIntegral_const,smul_eq_mul,mul_one]
  refine ⟨W,ht,?_⟩
  rw [hw]
  apply congrArg ENNReal.toReal
  unfold Model.perimeter Model.perimeterIn
  refine le_antisymm (iSup_le fun Y => iSup_le fun hY =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_lt_top σ _).ne).mpr (hU Y hY)) ?_
  apply le_iSup_of_le W
  apply le_iSup_of_le ht
  rw [hw,Measure.real,ENNReal.ofReal_toReal (measure_lt_top σ _).ne]

theorem convex_min_perimeter_attained (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ W : Model.X n → Model.X n, Model.test W univ ∧
      (Model.perimeter K).toReal = ∫ x in K, Model.divField W x := by
  obtain ⟨N,hN,ho⟩ := convex_min_normal_C1 hn hv hg hm
  exact perimeter_attained_of_normal_C1 hm.1 hN ho

end Crossing.Contact
end
