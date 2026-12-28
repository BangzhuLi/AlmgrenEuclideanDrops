import Frontier.OriginalCoreSquare
import Frontier.AlignedFamily
import Frontier.SlopeHausdorff
import Frontier.SlopeInterior
import Frontier.HorizontalRate

/-! Core convergence with an extended-valued conjugate. We use the
subgradient relation for the finite forward potential, including in
the estimate of inverse slopes. No global convexity of the real
representative of the conjugate is needed. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
section Static
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L B : ℝ≥0} {r b s C A M : ℝ}

theorem OriginalTransport.source_support
    (ht : OriginalTransport K E p T φ H U) :
    ∀ᵐ x ∂volume.restrict K, IsSubgradientOn φ univ (p x) (gradient φ (p x)) :=
  ht.source_derivatives.mono fun _ hx =>
    ConvexProximal.gradient_subgradient ht.convex hx.1.1.hasFDerivAt

theorem OriginalTransport.target_support (ht : OriginalTransport K E p T φ H U) :
    ∀ᵐ y ∂volume.restrict E, IsSubgradientOn φ univ (gradient (dualValue φ) y) y := by
  have hh := ht.forward_hessian.filter_mono ht.ac.ae_le
  rw [← ht.backward] at hh
  filter_upwards [ae_of_ae_map (gradient_measurable _).aemeasurable hh, ht.right] with y hy he
  have h : IsSubgradientOn φ univ (gradient (dualValue φ) y)
      (gradient φ (gradient (dualValue φ) y)) :=
    ConvexProximal.gradient_subgradient ht.convex hy.1.hasFDerivAt
  rwa [he] at h

end Static

variable {n : ℕ} {K C : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)} {P T u : ℕ → Model.X n → Model.X n}
  {φ : ℕ → Model.X n → ℝ} {p : Model.X n → Model.X n}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L : ℕ → ℝ≥0} {b : ℕ → Model.X n} {r v : ℝ}

theorem original_core_strong
    (hn : 1 ≤ n) (hs : ∀ j, Model.body (S j))
    (hr : ∀ j, S j ⊆ closedBall 0 r)
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hl : ∀ j, LipschitzOnWith (L j) (u j) (S j))
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) 0)
    {Y : ℕ → Model.X n → Model.X n}
    (h : DisplacementProductLimit S Y atTop K 0)
    (hp : ContinuousOn p (interior K))
    (hP : TendstoLocallyUniformlyOn P p atTop (interior K)) :
    ∀ x ∈ interior K, ∀ y ∈ interior K, x ≠ y → 0 < ⟪p x - p y, x-y⟫ := by
  intro x hx y hy hne
  have hv (j : ℕ) := Measure.measure_pos_of_nonempty_interior volume (hs j).2.2
  have hq (j : ℕ) : ∀ᵐ z ∂volume.restrict (S j), z ∈ interior (S j) := by
    rw [← interior_body_volume_eq (hs j)]
    exact ae_restrict_mem isOpen_interior.measurableSet
  obtain ⟨z,hz,hzx,_⟩ := h.paired_sequence hx hv hq
  obtain ⟨w,hw,hwy,_⟩ := h.paired_sequence hy hv hq
  have hzp := core_slope_tendsto isOpen_interior hp hP hx tendsto_id hzx
  have hwp := core_slope_tendsto isOpen_interior hp hP hy tendsto_id hwy
  have hdiff := hzx.sub hwy
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine lt_of_lt_of_le (show 0 < (Real.sqrt (1+r^2))⁻¹ * ‖x-y‖^2 by positivity) ?_
  refine le_of_tendsto_of_tendsto'
    ((hdiff.norm.pow 2).const_mul (Real.sqrt (1+r^2))⁻¹)
    ((hzp.sub hwp).inner (𝕜 := ℝ) hdiff) ?_
  intro j
  simp only [id_eq,heq]
  exact original_slope_strong hn (hs j) (hr j) (hu j) (hl j) (hz j) (hw j)

theorem original_core_graph_control
    (hs : ∀ j, Model.body (S j))
    (ht : ∀ j, OriginalTransport (S j) (E j) (P j) (T j) (φ j) (H j) (U j))
    (h : DisplacementProductLimit S
      (fun j x => gradient (φ j) (P j x) - b j) atTop K 0)
    (hp : ContinuousOn p (interior K))
    (hP : TendstoLocallyUniformlyOn P p atTop (interior K))
    (hstrict : ∀ x ∈ interior K, ∀ y ∈ interior K, x ≠ y → 0 < ⟪p x - p y, x-y⟫)
    (hc : IsCompact C) (hcu : C ⊆ interior K) :
    (∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      (∀ x ∈ C, ∀ r, IsSubgradientOn (φ j) univ r (x + b j) → ‖r‖ ≤ M) ∧
      (∀ᵐ y ∂volume.restrict (E j), y - b j ∈ C →
        ‖gradient (dualValue (φ j)) y‖ ≤ M)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (S j),
      x ∈ C → ‖gradient (φ j) (P j x) - b j - x‖ < ε) := by
  let Q := fun j x => IsSubgradientOn (φ j) univ (P j x) (gradient (φ j) (P j x))
  let R := fun j x z => IsSubgradientOn (φ j) univ z (x + b j)
  have hq (j : ℕ) : ∀ᵐ z ∂volume.restrict (S j), Q j z := (ht j).source_support
  have hv (j : ℕ) : 0 < volume (S j) :=
    Measure.measure_pos_of_nonempty_interior volume (hs j).2.2
  constructor
  · have hm : ∀ j, ∀ z, Q j z → ∀ x ∈ C, ∀ t, R j (x+0) t →
        0 ≤ ⟪x+0 - (gradient (φ j) (P j z) - b j),t - P j z⟫ := by
      intro j z hz x _ t htx
      rw [show x+0 - (gradient (φ j) (P j z) - b j) =
        x+0+b j - gradient (φ j) (P j z) by abel]
      exact ConvexProximal.subgradient_monotone htx hz
    obtain ⟨M,hM,hb⟩ := h.inverse_bounded hv hq hp hP hm hc hcu
    simp only [add_zero,R] at hb
    refine ⟨M,hM,?_⟩
    filter_upwards [hb] with j hj
    refine ⟨hj,?_⟩
    filter_upwards [(ht j).target_support] with y hy hyC
    exact hj (y-b j) hyC _ (by rwa [sub_add_cancel])
  intro ε hε
  have hm : ∀ j, ∀ x, Q j x → ∀ z, Q j z →
      0 ≤ ⟪P j x - P j z, (gradient (φ j) (P j x)-b j) -
        (gradient (φ j) (P j z)-b j)⟫ := by
    intro j x hx z hz
    rw [sub_sub_sub_cancel_right,real_inner_comm]
    exact ConvexProximal.subgradient_monotone hx hz
  filter_upwards [h.core_uniform hv hq hp hP hstrict hm hc hcu hε] with j hj
  filter_upwards [hq j] with x hx hxC
  simpa only [sub_zero] using hj x hxC hx

end Crossing.Contact
end

/-! Qualitative part of Paper I 10.1, for the same unbounded-target
graphs and unregularized slopes throughout. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K C : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)} {P T u : ℕ → Model.X n → Model.X n}
  {φ : ℕ → Model.X n → ℝ} {p : Model.X n → Model.X n}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L : ℕ → ℝ≥0} {b : ℕ → Model.X n} {r v : ℝ}

variable {g : Model.X n → ℝ} {B : ℝ} {d : ℕ → ℝ}

theorem original_slope_limit
    (hn : 1 ≤ n) (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w)
    (hs : ∀ j, Model.body (S j))
    (hH : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j)) :
    ∃ p : Model.X n → Model.X n, ContinuousOn p (interior K) ∧
      TendstoLocallyUniformlyOn (fun j => slope (envelope (S j)) (u j) 0)
        p atTop (interior K) := by
  obtain ⟨U,_,hc,hl⟩ := slope_locally_uniform_of_hausdorff (N := N) (u := u)
    (δ := fun _ => 0) hn hk hN hs hH
    (fun j x hx => hu j x (interior_subset hx)) (tendsto_const_nhds (x := (0:ℝ)))
  exact ⟨_,hc,hl⟩

theorem original_aligned_family
    (hn : 1 ≤ n) (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w)
    (hvK : volume K = ENNReal.ofReal v) (hs : ∀ j, Model.body (S j))
    (hH : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hl : ∀ j, LipschitzOnWith (L j) (u j) (S j))
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) 0)
    (ht : ∀ j, OriginalTransport (S j) (E j) (P j) (T j) (φ j) (H j) (U j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ B)
    (hd : Tendsto d atTop (𝓝 0))
    (he : InteriorDisplacementRate S (fun j => gradient (φ j) ∘ P j) d (interior K)) :
    ∃ (k : ℕ → ℕ) (t : ℕ → Model.X n), StrictMono k ∧
      DisplacementProductLimit (S ∘ k)
        (fun j x => gradient (φ (k j)) (P (k j) x) - t j) atTop K 0 ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -t j) '' E (k j)) K))
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in S (k j),
        min 1 (‖gradient (φ (k j)) (P (k j) x) - t j - x‖^2)) atTop (𝓝 0) ∧
      ∀ C : Set (Model.X n), IsCompact C → C ⊆ interior K →
        (∀ᶠ j in atTop, C ⊆ interior (S (k j))) ∧
        (∀ᶠ j in atTop, ∀ x ∈ C, x + t j ∈
          interior (convexHull ℝ (volume.restrict (E (k j))).support)) ∧
        (∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
          (∀ x ∈ C, ∀ r, IsSubgradientOn (φ (k j)) univ r (x + t j) → ‖r‖ ≤ M) ∧
          (∀ᵐ y ∂volume.restrict (E (k j)), y - t j ∈ C →
            ‖gradient (dualValue (φ (k j))) y‖ ≤ M)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (S (k j)),
          x ∈ C → ‖gradient (φ (k j)) (P (k j) x) - t j - x‖ < ε) := by
  let Y := fun j => gradient (φ j) ∘ P j
  have hy (j) : AEMeasurable (Y j) (volume.restrict (S j)) := by
    apply (gradient_measurable (φ j)).comp_aemeasurable
    rw [heq]
    exact (interior_slope_geometry hn (hs j) (hu j) (hl j)).2.1
  have hnK := hk.2.2.mono interior_subset
  have hnS := fun j => (hs j).2.2.mono interior_subset
  obtain ⟨R,_,hR⟩ := bounded_of_hausdorff hk.1 hnK (fun j => (hs j).1) hnS hH
  have hD := symmDiff_of_hausdorff hk.1 hnK hk.2.1 (fun j => (hs j).1) hnS
    (fun j => (hs j).2.1) hH
  obtain ⟨k,z,a,hk',_,hprod,_,hcost⟩ := he.alignment hd hn hk hvK
    (isCompact_closedBall 0 R) hR (fun j => (hs j).1.measurableSet)
    (fun _ _ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
      (fun _ => bot_le) (fun _ => measure_mono inter_subset_left))
    hy (fun j => (ht j).push) hE hpE
  let t := fun j => a + z j
  have hz : DisplacementProductLimit (S ∘ k)
      (fun j x => Y (k j) x - t j) atTop K 0 :=
    DisplacementProductLimit.center (Y := Y ∘ k) (b := z) hprod
  have hvE (j) : volume (E j) = volume K := (hE j).2.2.trans hvK.symm
  have hvS (j) : 0 < volume (S j) :=
    Measure.measure_pos_of_nonempty_interior volume (hs j).2.2
  refine ⟨k,t,hk',hz,?_,?_,?_⟩
  · exact DisplacementProductLimit.centered_targets (Y := Y ∘ k) (b := t) (E := E ∘ k)
      hz hn hk (fun j => (hE (k j)).2.1.1) (fun j => hvE (k j))
      (fun j => hy (k j)) (fun j => (ht (k j)).push)
  · have hw (j) (x) : Y (k j) x - z j - x - a = Y (k j) x - t j - x := by
      unfold t
      abel
    change Tendsto (fun j => ∫ x in S (k j), min 1 (‖Y (k j) x - z j - x - a‖^2))
      atTop (𝓝 0) at hcost
    simp only [hw] at hcost
    exact hcost
  intro C hC hsub
  have hh := aligned_support_hull_core (Y := Y ∘ k) (b := t) (E := E ∘ k)
    hz (fun j => hvS (k j)) (fun j => hy (k j)) (fun j => (ht (k j)).push) hC hsub
  refine ⟨hz.source_core (fun j => hs (k j)) hC hsub,?_,?_⟩
  · simpa only [add_zero,Function.comp_apply] using hh
  obtain ⟨p,hp,hP⟩ := original_slope_limit
    (S := S ∘ k) (u := u ∘ k) hn hk hN (fun j => hs (k j))
    (hH.comp hk'.tendsto_atTop) (fun j => hu (k j))
  have hP' : TendstoLocallyUniformlyOn (P ∘ k) p atTop (interior K) := by
    change TendstoLocallyUniformlyOn (fun j => P (k j)) p atTop (interior K)
    simp only [heq]
    exact hP
  have hstrict := original_core_strong (P := P ∘ k) hn (fun j => hs (k j))
    (fun j => hR (k j)) (fun j => hu (k j)) (fun j => hl (k j))
    (fun j => heq (k j)) hz hp hP'
  exact original_core_graph_control (P := P ∘ k) (b := t) (φ := φ ∘ k)
    (E := E ∘ k) (fun j => hs (k j)) (fun j => ht (k j)) hz hp hP' hstrict hC hsub

end Crossing.Contact
end

/-! Paper I Lemma 9.2 on compact source supports for original
transport, including unbounded targets of finite first moment. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L B : ℝ≥0} {r b s C A M : ℝ}

variable {V : Model.X n → Model.X n} {χ g : Model.X n → ℝ} {P₀ v d : ℝ}

private theorem original_budget {f u t : Model.X n → ℝ}
    (hm : 0 ≤ M) (hi : IntegrableOn f E)
    (hh : |∫ y in E, f y| ≤ C*d)
    (hu : Measurable u) (ht : IntegrableOn t E)
    (hb : (∫ y in E, t y) ≤ b * Real.sqrt d)
    (he : ∀ᵐ y ∂volume.restrict E, |f y - u y| ≤ M * t y) :
    |∫ y in E, u y| ≤ C * d + M * (b * Real.sqrt d) := by
  have hi' : IntegrableOn (fun y => f y - u y) E :=
    (ht.const_mul M).mono' (hi.1.sub hu.aestronglyMeasurable) (by
      filter_upwards [he] with y hy
      rw [Real.norm_eq_abs]
      exact hy)
  have hu' : IntegrableOn u E := by
    simpa only [IntegrableOn,Pi.sub_def,sub_sub_cancel] using hi.sub hi'
  have h' : |∫ y in E, f y - u y| ≤ M * (b * Real.sqrt d) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (ht.const_mul M) ?_).trans ?_
    · filter_upwards [he] with y hy
      rw [Real.norm_eq_abs]
      exact hy
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hm
  rw [integral_sub hi hu'] at h'
  refine (le_trans (b := |(∫ y in E, f y) - ((∫ y in E, f y) - (∫ y in E, u y))|)
    (by rw [sub_sub_cancel]) ((abs_sub _ _).trans (add_le_add hh h')))

theorem OriginalTransport.smooth_core_rate
    (hn : 1 ≤ n) (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (ht : OriginalTransport K E (slope (envelope K) u 0) T φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (hdef : inverseLoss E (dualValue φ) U + (∫ x in K, J x) = d)
    (he : Model.finitePerimeter E) (hvol : volume E ≠ ⊤)
    (hper : (Model.perimeter E).toReal ≤ P₀) (hsize : volume.real E ≤ v)
    (hC : SlopeControl n (heightScale r) b s C) (hχ : SlopeCut χ b s)
    (hcore : ∀ x ∈ interior K, x ∈ tsupport V →
      let z := slope (envelope K) u 0 x
      χ z = 1 ∧ fderiv ℝ χ z = 0 ∧ ‖z‖ ≤ b)
    (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hm : 0 ≤ M)
    (hp : ∀ a, ‖displacementWeight V g a‖ ≤ M)
    (hp' : ∀ a, ‖fderiv ℝ (displacementWeight V g) a‖ ≤ M) :
    |∫ x in K, g (gradient φ (slope (envelope K) u 0 x) - x) * Model.divField V x| ≤
      C * M * d + n * M * (slopeRootScale r b P₀ v * Real.sqrt d) := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hvol⟩
  let p := slope (envelope K) u 0
  let q := gradient (dualValue φ)
  let X := T ∘ q
  let Y := gradient φ ∘ p
  let F := fun y => g (y - X y) * Model.divField V (X y)
  have hT := ht.inverse_lip_height hn hk hr hu hl
  have hX : Measurable X := hT.continuous.measurable.comp (gradient_measurable _)
  have h₁ : Measurable (Model.divField V) := by
    rw [show Model.divField V = traceDiv V from funext (divField_eq_traceDiv V)]
    exact (traceDiv_continuous_C1 hV).measurable
  have hf : Measurable F := (hg.continuous.measurable.comp (measurable_id.sub hX)).mul
    (h₁.comp hX)
  have hy := (gradient_measurable φ).comp_aemeasurable
    (interior_slope_geometry hn hk hu hl).2.1
  have heq : (∫ x in K, g (Y x - x) * Model.divField V x) = ∫ y in E, F y := by
    rw [← ht.push,integral_map hy hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ht.source_identity] with x hx
    simp only [Function.comp_apply,F,X,q,Y,p,hx]
  change |∫ x in K, g (Y x - x) * Model.divField V x| ≤ _
  rw [heq]
  have hpa := ht.toZeroScalePair.passage hn he hvol ht.ac
  have hac : (volume.restrict E).map (gradient (dualValue φ)) ≪ volume := by
    rw [ht.backward]
    exact ht.ac
  have hx (a) (w : Model.X n) :
      ‖fderiv ℝ (displacementWeight V g) a (w,0)‖ ≤ M * ‖w‖ := by
    refine ((fderiv ℝ (displacementWeight V g) a).le_opNorm _).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hp' _) (norm_nonneg _)
  obtain ⟨hi,hbound⟩ := hpa.localized hac hT hC hχ (displacementWeight_C1 hV hg) hp hx hp'
  have hpos : ∀ᵐ y ∂volume.restrict E, 0 ≤ inverseCost (q y) (U y) := by
    filter_upwards [ht.inverse_hessian] with y hy
    exact inverse_cost_positive hy.2.2.2.1 (fun t => by rw [real_inner_comm]; exact hy.2.2.1 t)
  obtain ⟨hj,hj₀,hj'⟩ := ht.pull_integrable hd.integrable hd.nonneg
  have ha : 0 ≤ slopeFactor r b := by unfold slopeFactor; positivity
  have hv' : (volume.restrict E).real univ ≤ v := by
    simpa only [measureReal_def,Measure.restrict_apply_univ] using hsize
  have hbudget := integral_root_budget (heightScale r).coe_nonneg ha
    (pow_nonneg (W_pos b).le 3) hj hd.inverse_integrable hj₀ hpos
    (hj'.trans_le ((le_add_of_nonneg_left hd.inverse_nonneg).trans_eq hdef))
    ((sub_nonneg.mp hd.inverse_nonneg).trans hper) hv'
  have hle : inverseLoss E (dualValue φ) U ≤ d :=
    (le_add_of_nonneg_right (integral_nonneg_of_ae hd.nonneg)).trans_eq hdef
  refine original_budget (by positivity) hi
    (hbound.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg hC.pos.le hm))) hf
    hbudget.1 hbudget.2 ?_
  filter_upwards [ht.core_estimates hn hk hr hu hl hd] with y hy'
  have hz := hcore _ (ht.inverse_range (q y))
  have heqy : slope (envelope K) u 0 (T (q y)) = q y := ht.inverse_right _
  simp only [heqy] at hz
  refine slopeDiv_diagonal hV hg (hp' _) hm
    (fun h => ⟨(hz h).1,(hz h).2.1⟩) ?_ (rootControl_nonneg _ _ _)
  exact fun h => (hy' b (hz h).2.2).1

end Crossing.Contact
end

/-! Paper I 9.2 for bounded Lipschitz weights and the original
source sequence. No compact support or second moment of E. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
section Fixed
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L B : ℝ≥0} {r b s C A M : ℝ}

variable {V : Model.X n → Model.X n} {χ g : Model.X n → ℝ} {P₀ v d : ℝ}

private theorem original_scale_le (n : ℕ) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hd : 0 ≤ d) (ha : 0 ≤ A) :
    C * (3 * (M+1) * A) * d + n * (3 * (M+1) * A) *
      (slopeRootScale r b P₀ v * Real.sqrt d) ≤
      slopeInteriorScale n C M r b P₀ v * A * (Real.sqrt d + d) := by
  let t := slopeRootScale r b P₀ v
  let w := 3 * (M+1) * A
  have hw : 0 ≤ w := by unfold w; positivity
  have h := (mul_le_mul_of_nonneg_left (le_abs_self t)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (Real.sqrt_nonneg d)))
  have h₁ := mul_nonneg (mul_nonneg hc hw) (Real.sqrt_nonneg d)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (abs_nonneg t)) hd
  unfold slopeInteriorScale
  dsimp only [t,w] at h h₁ h₂
  linarith only [h,h₁,h₂]

theorem OriginalTransport.core_rate
    (hn : 1 ≤ n) (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (ht : OriginalTransport K E (slope (envelope K) u 0) T φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (hdef : inverseLoss E (dualValue φ) U + (∫ x in K, J x) = d)
    (he : Model.finitePerimeter E) (hvol : volume E ≠ ⊤)
    (hper : (Model.perimeter E).toReal ≤ P₀) (hsize : volume.real E ≤ v)
    (hC : SlopeControl n (heightScale r) b s C) (hχ : SlopeCut χ b s)
    (hcore : ∀ x ∈ interior K, x ∈ tsupport V →
      let z := slope (envelope K) u 0 x
      χ z = 1 ∧ fderiv ℝ χ z = 0 ∧ ‖z‖ ≤ b)
    (hV : ContDiff ℝ 1 V) (hm : 0 ≤ M)
    (hv : ∀ x, ‖V x‖ ≤ M) (hv' : ∀ x, ‖fderiv ℝ V x‖ ≤ M)
    (hg : LipschitzWith B g) (hA : ∀ z, ‖g z‖ ≤ A) :
    |∫ x in K, g (gradient φ (slope (envelope K) u 0 x) - x) * Model.divField V x| ≤
      slopeInteriorScale n C M r b P₀ v * (A + B) * (Real.sqrt d + d) := by
  have ha := (norm_nonneg _).trans (hA 0)
  have hd' : 0 ≤ d := (add_nonneg hd.inverse_nonneg (integral_nonneg_of_ae hd.nonneg)).trans_eq hdef
  by_cases h₀ : A = 0
  · have hzero (z) : g z = 0 := norm_le_zero_iff.mp ((hA z).trans_eq h₀)
    simp only [hzero,zero_mul,integral_zero,abs_zero]
    unfold slopeInteriorScale
    have hc := hC.pos
    positivity
  have hbase := (interior_slope_geometry hn hk hu hl).2.1
  have hy := (gradient_measurable φ).comp_aemeasurable hbase
  refine smooth_weight_transfer hk.1 hy hV hg hA ?_
  intro f hf' h₁ h₂
  obtain ⟨h₃,h₄⟩ := displacementWeight_bound hV hf' (M := M+1) (b := A+B)
    (by positivity) (fun x => (hv x).trans (le_add_of_nonneg_right zero_le_one))
    (fun x => (hv' x).trans (le_add_of_nonneg_right zero_le_one))
    (fun x => (h₁ x).trans (le_add_of_nonneg_right B.coe_nonneg))
    (fun x => (h₂ x).trans (le_add_of_nonneg_left ha))
  exact (ht.smooth_core_rate hn hk hr hu hl hd hdef he hvol hper hsize hC hχ
    hcore hV hf' (by positivity) h₃ h₄).trans
    (original_scale_le n hC.pos.le hm hd' (by positivity))

end Fixed

variable {n : ℕ} {K C : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)} {P T u : ℕ → Model.X n → Model.X n}
  {φ : ℕ → Model.X n → ℝ} {p : Model.X n → Model.X n}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L : ℕ → ℝ≥0} {b : ℕ → Model.X n} {r v : ℝ}

variable {g : Model.X n → ℝ} {P₀ : ℝ} {d : ℕ → ℝ} {J : ℕ → Model.X n → ℝ}

theorem original_interior_displacement_rate
    (hn : 1 ≤ n) (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w) (hs : ∀ j, Model.body (S j))
    (hH : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hl : ∀ j, LipschitzOnWith (L j) (u j) (S j))
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) 0)
    (ht : ∀ j, OriginalTransport (S j) (E j) (P j) (T j) (φ j) (H j) (U j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ P₀)
    (hD : ∀ j, TransportDefect (S j) (E j) (P j) (φ j) (dualValue (φ j)) (H j) (U j)
      (fun x => (radius (envelope (S j)) (u j) x)⁻¹) (J j))
    (hdef : ∀ j, inverseLoss (E j) (dualValue (φ j)) (U j) + (∫ x in S j, J j x) = d j) :
    InteriorDisplacementRate S (fun j => gradient (φ j) ∘ P j) d (interior K) := by
  obtain ⟨r,_,hr⟩ := bounded_of_hausdorff hk.1 (hk.2.2.mono interior_subset)
    (fun j => (hs j).1) (fun j => (hs j).2.2.mono interior_subset) hH
  obtain ⟨p,hp,hP⟩ := original_slope_limit hn hk hN hs hH hu
  intro V hV hvt hvs M hm' hv' hv''
  obtain ⟨a,ha⟩ := hvt.exists_bound_of_continuousOn (hp.mono hvs)
  have hun := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_interior).mp hP
    (tsupport V) hvs hvt
  obtain ⟨χ,b,s,hb,hχ,hflat⟩ := exists_slope_cut n (a+1)
  obtain ⟨C,hC⟩ := exists_slope_control n (heightScale r) hb s
  refine ⟨slopeInteriorScale n C M r b P₀ v,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hun 1 zero_lt_one] with j hj
  intro f A hf B hB
  have hvol : volume.real (E j) ≤ v :=
    (show volume.real (E j) = v by
      rw [measureReal_def,(hE j).2.2,ENNReal.toReal_ofReal (hE j).1.le]).le
  have ht' := ht j
  have hd' := hD j
  rw [heq j] at ht' hd' ⊢
  refine ht'.core_rate hn (hs j) (hr j) (hu j) (hl j) hd' (hdef j) (hE j).2.1
    ((hE j).2.2.trans_ne ENNReal.ofReal_ne_top) (hpE j) hvol hC hχ ?_
    (hV.of_le (by simp)) hm' hv' hv'' hf hB
  intro x _ hx
  apply hflat
  have h₁ := hj x hx
  let z := slope (envelope (S j)) (u j) 0 x
  have h₂ : dist (p x) z < 1 := h₁
  have h₃ := abs_norm_sub_norm_le (p x) z
  rw [← dist_eq_norm] at h₃
  have h₄ := (abs_le.mp h₃).1
  change ‖z‖ ≤ _
  linarith only [h₂,h₄,ha x hx]

end Crossing.Contact
end
