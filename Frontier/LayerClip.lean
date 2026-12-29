module

public import Frontier.RollingArea

@[expose] public section

/-! Testing the Gauss law by a clipped scalar multiple. The boundary
of the positivity set need not be null. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}
variable {D : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}

theorem layer_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Model.X n → Y}
    (hf : LocallyLipschitz f) (hF : LocallyLipschitz F) :
    LocallyLipschitz (fun x => f x • F x) := by
  have h : ContDiff ℝ 1 (fun z : ℝ × Y => z.1 • z.2) := by fun_prop
  exact h.locallyLipschitz.comp (hf.prodMk hF)

theorem layer_lip {Y : Type*} [MetricSpace Y] {F : Model.X n → Y}
    (hf : LocallyLipschitz F) (hk : Model.body K) : ∃ L, LipschitzOnWith L F K :=
  hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk.1

theorem layer_diff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {F : Model.X n → Y} (hf : LocallyLipschitz F)
    (hk : Model.body K) : ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ F x := by
  obtain ⟨_,hl⟩ := layer_lip hf hk
  have h : ∀ᵐ x ∂volume, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  filter_upwards [ae_restrict_mem hk.1.measurableSet,ae_restrict_of_ae h,
    hl.ae_differentiableWithinAt hk.1.measurableSet] with x hx hb hd
  exact hd.differentiableAt (mem_interior_iff_mem_nhds.mp (by
    by_contra h'
    exact hb ⟨subset_closure hx,h'⟩))

theorem layer_trace_product (hf : DifferentiableAt ℝ f x)
    (hw : DifferentiableAt ℝ W x) :
    traceDiv (fun y => f y • W y) x = f x * traceDiv W x + fderiv ℝ f x (W x) := by
  have he := (hf.hasFDerivAt.smul hw.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y • W y) x = _ at he
  rw [traceDiv,he]
  change LinearMap.trace ℝ (Model.X n)
    (f x • (fderiv ℝ W x).toLinearMap + (fderiv ℝ f x).toLinearMap.smulRight (W x)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  rfl

theorem layer_positive_trace (hf : DifferentiableAt ℝ f x)
    (hp : DifferentiableAt ℝ (fun y => max 0 (f y)) x)
    (hw : DifferentiableAt ℝ W x) :
    traceDiv (fun y => max 0 (f y) • W y) x =
      {y | 0 ≤ f y}.indicator (traceDiv (fun y => f y • W y)) x := by
  rw [layer_trace_product hp hw]
  by_cases hx : 0 ≤ f x
  · have h : IsLocalMin (fun z => max 0 (f z) - f z) x := by
      filter_upwards with z
      simp only [max_eq_right hx,sub_self]
      exact sub_nonneg.mpr (le_max_right _ _)
    have hd := h.fderiv_eq_zero
    rw [fderiv_fun_sub hp hf,sub_eq_zero] at hd
    rw [Set.indicator_of_mem (show x ∈ {y | 0 ≤ f y} from hx),hd,
      max_eq_right hx,layer_trace_product hf hw]
  · have h : IsLocalMin (fun z => max 0 (f z)) x := by
      filter_upwards with z
      rw [max_eq_left (lt_of_not_ge hx).le]
      exact le_max_left ..
    rw [Set.indicator_of_notMem (show x ∉ {y | 0 ≤ f y} from hx),
      h.fderiv_eq_zero,max_eq_left (lt_of_not_ge hx).le]
    simp

theorem layer_clip_gauss {σ : Measure (Model.X n)}
    (hk : Model.body K) (hg : GaussLaw K V volume σ)
    (hf : LocallyLipschitz f) (hw : LocallyLipschitz W)
    (hb : ∀ x ∈ frontier K, f x ≤ 0) :
    (∫ x in K ∩ {y | 0 ≤ f y}, traceDiv (fun y => f y • W y) x) = 0 := by
  have hp := hf.const_max 0
  have he := (hg _ (layer_lip (layer_smul hp hw) hk)).2.2
  have hm : MeasurableSet {y | 0 ≤ f y} := isClosed_le continuous_const hf.continuous
    |>.measurableSet
  rw [← setIntegral_indicator hm]
  refine (integral_congr_ae ?_).trans (he.trans ?_)
  · filter_upwards [layer_diff hf hk,layer_diff hp hk,layer_diff hw hk] with x h1 h2 h3
    exact (layer_positive_trace h1 h2 h3).symm
  · rw [skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    refine (setIntegral_congr_fun isClosed_frontier.measurableSet
      (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro x hx
    simp only [max_eq_left (hb x hx),zero_smul,inner_zero_right]

end Crossing.Contact
end
