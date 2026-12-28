import Frontier.ForwardScale
import Frontier.ForwardCap

/-! Forward comparison for bounded smooth test gradients at zero scale.
The error allowance and the auxiliary map both vary with the index. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis
variable {n : ℕ} {K : Set (Model.X n)} {u N p Z V : Model.X n → Model.X n} {L : ℝ≥0}
    {g f : Model.X n → ℝ} {a s r C : ℝ}

def ForwardMass (K : Set (Model.X n)) (p : Model.X n → Model.X n)
    (f g : Model.X n → ℝ) (V : Model.X n → Model.X n)
    (A : Model.X n → Model.X n →L[ℝ] Model.X n) : Prop :=
  let w := fun x => forwardWork (normal ∘ p) f 0 x ((A (p x)).comp (fderiv ℝ p x))
  IntegrableOn w K volume ∧ (∀ᵐ x ∂volume.restrict K, 0 ≤ w x) ∧
    (∫ x in K, w x) ≤ ∫ x in K, inner ℝ (gradient g x) (V (p x))

theorem ForwardScale.smooth_test (hd : ForwardScale K p Z f g s r)
    (hk : Model.body K) (hV : ContDiff ℝ 1 V) (hb : ∀ y, ‖V y‖ ≤ C)
    (hs : ∀ y, (fderiv ℝ V y).toLinearMap.IsSymmetric ∧
       ∀ w, 0 ≤ inner ℝ w (fderiv ℝ V y w)) :
    let w := fun x => forwardWork Z f s x ((fderiv ℝ V (p x)).comp (fderiv ℝ p x))
    IntegrableOn w K volume ∧ (∀ᵐ x ∂volume.restrict K, 0 ≤ w x) ∧
    (∫ x in K, w x) ≤ (∫ x in K, inner ℝ (gradient g x) (V (p x))) + r*C := by
  intro w
  obtain ⟨⟨M,hp⟩,hpos,ht⟩ := hd
  obtain ⟨J,hJ⟩ := hV.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hk.1.image_of_continuousOn hp.continuousOn)
  have hl : LipschitzOnWith (J * M) (V ∘ p) K := hJ.comp hp (mapsTo_image p K)
  obtain ⟨hi,hbound⟩ := ht _ C _ hl (fun x _ => hb (p x))
  have heq : pairing Z (V ∘ p) f s =ᵐ[volume.restrict K] w := by
    filter_upwards [ae_diff_of_null_frontier hk.1.measurableSet (hk.2.1.addHaar_frontier volume) hp]
      with x hx
    unfold pairing w forwardWork
    rw [fderiv_comp x (hV.differentiable one_ne_zero _) hx]
  refine ⟨hi.congr heq,?_,?_⟩
  · exact hpos.mono fun x hx => hx _ (hs _).1 (hs _).2
  · rw [← integral_congr_ae heq]
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hbound)

theorem gradient_cost_converges (hk : Model.body K) (hg : ContDiff ℝ 2 g)
    {Y : ℕ → Model.X n → Model.X n} {y : Model.X n → Model.X n}
    {B : Model.X n → ℝ} (hB : IntegrableOn B K volume)
    (hm : ∀ j, AEMeasurable (Y j) (volume.restrict K))
    (hb : ∀ j, ∀ᵐ x ∂volume.restrict K, ‖Y j x‖ ≤ B x)
    (hy : ∀ᵐ x ∂volume.restrict K, Tendsto (fun j => Y j x) atTop (𝓝 (y x))) :
    Tendsto (fun j => ∫ x in K, inner ℝ (gradient g x) (Y j x))
      atTop (𝓝 (∫ x in K, inner ℝ (gradient g x) (y x))) := by
  have hgc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (Model.X n)).symm.continuous.comp (hg.continuous_fderiv (by decide))
  obtain ⟨M,hM⟩ := hk.1.exists_bound_of_continuousOn hgc.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun x => M * B x) ?_
    (hB.const_mul M) ?_ ?_
  · intro j
    exact continuous_inner.comp_aestronglyMeasurable
      (hgc.aestronglyMeasurable.prodMk (hm j).aestronglyMeasurable)
  · intro j
    filter_upwards [hb j,ae_restrict_mem hk.1.measurableSet] with x hx hx'
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hM _ hx') hx (norm_nonneg _)
      ((norm_nonneg _).trans (hM _ hx')))
  · filter_upwards [hy] with x hx
    exact tendsto_const_nhds.inner hx

private theorem work_limit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {Q R : ℕ → X →L[ℝ] X}
    {D M : X →L[ℝ] X} {t : ℕ → ℝ} {c : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hd : Tendsto Q atTop (𝓝 D)) (hm : Tendsto R atTop (𝓝 M)) :
    Tendsto (fun j => stressProduct (c + t j) (Q j) (R j)) atTop
      (𝓝 (stressProduct c D M)) := by
  have hct : Tendsto (fun j => c + t j) atTop (𝓝 c) := by simpa using ht.const_add c
  let T (z : ℝ × (X →L[ℝ] X) × (X →L[ℝ] X)) := stressProduct z.1 z.2.1 z.2.2
  let z (j : ℕ) := (c+t j,Q j,R j)
  have hz : Tendsto z atTop (𝓝 (c,D,M)) := hct.prodMk_nhds (hd.prodMk_nhds hm)
  have hT : Continuous T := continuous_stressProduct X
  change Tendsto (T ∘ z) atTop (𝓝 (T (c,D,M)))
  exact (hT.tendsto (c,D,M)).comp hz

set_option maxHeartbeats 600000 in
/-- Smooth bounded test gradients first, the target cap later. -/
theorem forward_mass_smooth (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g)
    (hV : ContDiff ℝ 1 V) (hb : ∀ y, ‖V y‖ ≤ C)
    (hs : ∀ y, (fderiv ℝ V y).toLinearMap.IsSymmetric ∧
       ∀ w, 0 ≤ inner ℝ w (fderiv ℝ V y w)) :
    ForwardMass K (slope (envelope K) u 0) (fun x => a - g x) g V (fderiv ℝ V) := by
  obtain ⟨δ,t,e,hd,ht,ht',he,hfam⟩ := forward_scale_family hn hk hu hl hc hN ho hlaw hg hg'
  let p := fun r => slope (envelope K) u r
  let Z := fun r => normal ∘ p r
  let f := fun x => a - g x
  let w := fun j x => forwardWork (Z (δ j)) f (t j) x
    ((fderiv ℝ V (p (δ j) x)).comp (fderiv ℝ (p (δ j)) x))
  have hw (j : ℕ) := (hfam j).smooth_test hk hV hb hs
  have hlim : ∀ᵐ x ∂volume.restrict K,
      Tendsto (fun j => p (δ j) x) atTop (𝓝 (p 0 x)) ∧
      Tendsto (fun j => fderiv ℝ (p (δ j)) x) atTop (𝓝 (fderiv ℝ (p 0) x)) ∧
      Tendsto (fun j => fderiv ℝ (Z (δ j)) x) atTop (𝓝 (fderiv ℝ (Z 0) x)) := by
    have hm : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
      rw [← interior_body_volume_eq hk]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [hm,hl.ae_differentiableWithinAt (μ := volume) hk.1.measurableSet] with x hx hx'
    exact (slope_differential_limit hn hk hu hl hd ht hx
      (hx'.differentiableAt (mem_interior_iff_mem_nhds.mp hx))).2
  have hB : IntegrableOn (fun _ => C) K volume :=
    continuousOn_const.integrableOn_compact hk.1
  have hcost := gradient_cost_converges (Y := fun j x => V (p (δ j) x)) (y := V ∘ p 0)
    hk hg hB (fun j => (hV.continuous.comp_continuousOn
      (hfam j).1.choose_spec.continuousOn).aemeasurable hk.1.measurableSet)
    (fun _ => Eventually.of_forall fun _ => hb _) (hlim.mono fun _ h => (hV.continuous.tendsto _).comp h.1)
  have hcost' := hcost.add (he.mul_const C)
  rw [zero_mul,add_zero] at hcost'
  refine integral_limit_le_of_nonneg_tendsto (F := w) (fun j => (hw j).1)
    (fun j => (hw j).2.1) (fun j => (hw j).2.2) hcost' ?_
  filter_upwards [hlim] with x hx
  have hcomp : Continuous (fun z : (Model.X n →L[ℝ] Model.X n) ×
        (Model.X n →L[ℝ] Model.X n) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  have hM := (hcomp.tendsto (fderiv ℝ V (p 0 x), fderiv ℝ (p 0) x)).comp
    ((((hV.continuous_fderiv one_ne_zero).tendsto _).comp hx.1).prodMk_nhds hx.2.1)
  have h := work_limit (c := f x) ht' hx.2.2 hM
  change Tendsto (fun j => w j x) atTop (𝓝 (forwardWork (Z 0) f 0 x
    ((fderiv ℝ V (p 0 x)).comp (fderiv ℝ (p 0) x))))
  simpa only [w,forwardWork,stressTensor,traceDiv,stressProduct,sub_add_eq_add_sub,
    add_zero,Function.comp_apply] using h

end Crossing.Contact
end
