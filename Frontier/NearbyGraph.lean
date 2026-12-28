import Frontier.CalibratedFrequent
import Frontier.LayerGraph
import Frontier.ApproxInverse
import Frontier.DefectTransfer

/-! Paper I, §10.1. Uniform displacement near a fixed limiting body.
Inputs describe individual regularized transportation problems. No
failure sequence, lower bound on the loss, or ratio hypothesis is used.
The diameter of the bounded target may vary without bound. -/

open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c M : ℝ}

/-- One graph and its local geometric data. `η` measures both the size of
a signed-distance neighborhood and the budget for regularization. -/
structure NearbyGraph (K : Set (Model.X n)) (v c M η : ℝ) where
  S : Set (Model.X n)
  E : Set (Model.X n)
  f : Model.X n → ℝ
  b : ℝ
  d : ℝ
  stationary : StationaryGeometry f S b
  convex : ConvexOn ℝ S f
  bound : ∀ x ∈ S, b - f x ≤ M
  chord : ∀ p w, Outer S p w → ∀ y ∈ S, c * ‖y-p‖^2 ≤ inner ℝ w (p-y)
  lower : {x | signedSupport K x ≤ -η} ⊆ S
  upper : S ⊆ {x | signedSupport K x ≤ η}
  mass : volume S = ENNReal.ofReal v
  target : Model.adm v E
  bounded : Bornology.IsBounded E
  graph : CalibratedGraph S E d η

namespace NearbyGraph
variable {η : ℝ}

def forward (h : NearbyGraph K v c M η) : Model.X n → Model.X n :=
  gradient h.graph.Φ ∘ slope (envelope h.S) h.graph.u h.graph.δ

def trunc (h : NearbyGraph K v c M η) (u : Model.X n) : ℝ :=
  ∫ x in h.S, min 1 (‖h.forward x-x-u‖ ^ 2)

theorem measurable (h : NearbyGraph K v c M η) :
    AEMeasurable h.forward (volume.restrict h.S) :=
  (transport_backward_support h.stationary.1.1.measurableSet h.graph.transport).1

theorem nonnegative (h : NearbyGraph K v c M η) : 0 ≤ h.d :=
  realized_nonneg h.graph.realized

theorem trunc_min (h : NearbyGraph K v c M η) :
    ∃ u, ∀ z, h.trunc u ≤ h.trunc z := by
  let _ : IsFiniteMeasure (volume.restrict h.S) :=
    ⟨by rw [restrict_apply_univ]; exact h.stationary.1.1.measure_lt_top⟩
  exact exists_truncated_shift (h.measurable.sub aemeasurable_id).aestronglyMeasurable

theorem trunc_le (h : NearbyGraph K v c M η) (hv : 0 ≤ v) (u : Model.X n) :
    h.trunc u ≤ v := by
  have hf : volume h.S ≠ ⊤ := h.stationary.1.1.measure_ne_top
  refine le_trans (integral_mono (trunc_displacement_integrable hf h.measurable u)
    (integrableOn_const (C := (1:ℝ)) hf) (fun _ => min_le_left _ _)) ?_
  rw [setIntegral_const,smul_eq_mul,mul_one, measureReal_def, h.mass, ENNReal.toReal_ofReal hv]

open Crossing.MetricOT
section Paired
variable {E : Set (Model.X n)} {u : Model.X n → Model.X n}
  {φ Φ ψ J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {C δ : ℝ}

/-- Test the algebraic paired density with a unit constant gap. This
recovers the inverse trace itself without any derivative cost. -/
theorem inverse_on_graph
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u δ x)
      (fderiv ℝ (slope (envelope K) u δ) x) ≤ C) :
    let p := slope (envelope K) u δ
    ∀ᵐ x ∂volume.restrict K, let y := gradient Φ (p x)
      |inverseCost (gradient ψ y) (U y)| ≤ layerPairConstant 0 1 C (W (1/(2*c))) *
        (1 + J x) := by
  intro p
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hu hl
  have hpm := hp.continuousOn.aemeasurable (μ := volume) hk.1.measurableSet
  have hym := (gradient_measurable Φ).comp_aemeasurable hpm
  have hfr : ∀ᵐ x ∂(volume : Measure (Model.X n)), x ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  have hess : ∀ᵐ x ∂volume.restrict K, HessianAt Φ (H (p x)) (p x) :=
    ae_of_ae_map hpm (ht.hessian.2.filter_mono ht.source.ae_le)
  have hess' : ∀ᵐ x ∂volume.restrict K, HessianAt ψ (U (gradient Φ (p x))) (gradient Φ (p x)) :=
    ae_of_ae_map hym (by rw [ht.push]; exact ae_restrict_of_ae ht.inverse_hessian.2)
  filter_upwards [ae_restrict_mem hk.1.measurableSet,ae_restrict_of_ae hfr,ht.slope,
    ht.identities,hd.controls,hd.nonneg,hess,hess',htrace] with x hx hnf hp' hid hJ hj hH hU ht'
  have hi : x ∈ interior K := by
    by_contra h
    exact hnf ⟨subset_closure hx,h⟩
  have hsg : (fderiv ℝ p x).toLinearMap.IsSymmetric :=
    symmetric_support_derivative hk.2.1 hk.2.2 (fun _ => envelope_slope_gradient hk hu hl hδ) hx hp'.1
  have hu' (v) : 0 ≤ inner ℝ (fderiv ℝ p x v) v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hp'.2 v hv).le
  have hsp := spectral_pair hsg hp'.2 hH.2.2.2.1 hH.2.2.1 hid.2.1
    (congrArg ContinuousLinearMap.toLinearMap hid.2.2)
  have hb := inv_pos.mpr (mul_pos (envelope_height_positive hk hδ hx) (W_pos (p x)))
  have ha := collar_scale hn hk hu hc hch hδ hδ' hi
  intro y
  have hy : gradient ψ y = p x := hid.1
  rw [hy]
  have htest := layer_flux_paired (τ := fun _ => 1) (s := 0) (D := 0) (y := y)
    (q := p x) (U := U y) (a := W (1/(2*c))) hsp hJ hsg hU.2.2.2.1 hu' ht' hb hj
    (by rw [inv_inv]; exact ha) (le_refl (0:ℝ)) zero_le_one zero_le_one
    (by intro; simp) (by simp) (by simp)
  simpa [layerFluxDensity] using htest

end Paired

def perimeterFactor (a M c : ℝ) :=
  |layerPairConstant 0 1 (collarStationaryBound a M 1) (W (1/(2*c)))|

/-- Derive the perimeter bound used for compactness from the same
regularized inverse graph. Neither a target diameter nor a perimeter
constant occurs on the right hand side. -/
theorem perimeter_bound (h : NearbyGraph K v c M η)
    (hn : 1 ≤ n) (hv : 0 ≤ v) (hc : 0 < c) (hη : η ≤ 1)
    {x : Model.X n} {a : ℝ} (ha : 0 < a) (hi : closedBall x a ⊆ h.S) :
    (Model.perimeter h.E).toReal ≤ h.d + perimeterFactor a M c * (v + h.d) := by
  have htrace := collar_stationary_trace hn h.stationary h.convex h.bound h.graph.supports
    h.graph.lip h.graph.positive (h.graph.cost.trans hη) ha hi
  have hp := inverse_on_graph hn h.stationary.1 h.graph.supports h.graph.lip hc h.chord
    h.graph.positive h.graph.unit h.graph.transport h.graph.defect htrace
  let f := fun y => inverseCost (gradient h.graph.ψ y) (h.graph.U y)
  have hf : Measurable f := (inverseCost_continuous _).measurable.comp
    ((gradient_measurable h.graph.ψ).prodMk h.graph.transport.inverse_hessian.1)
  have hmap : (volume.restrict h.S).map h.forward = volume.restrict h.E :=
    h.graph.transport.push
  have hfi : Integrable f ((volume.restrict h.S).map h.forward) := by
    rw [hmap]
    exact h.graph.defect.inverse_integrable
  have hY := hfi.comp_aemeasurable h.measurable
  have hi₁ : Integrable (fun _ => (1 : ℝ)) (volume.restrict h.S) :=
    integrableOn_const h.stationary.1.1.measure_ne_top
  have hA : 0 ≤ perimeterFactor a M c := abs_nonneg _
  have hle : ∀ᵐ z ∂volume.restrict h.S,
      (f ∘ h.forward) z ≤ perimeterFactor a M c * (1 + h.graph.J z) := by
    filter_upwards [hp,h.graph.defect.nonneg] with z hz hj
    exact (le_abs_self _).trans (hz.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [hj])))
  have hbound : (∫ y in h.E, f y) ≤
      perimeterFactor a M c * (v + ∫ z in h.S, h.graph.J z) := by
    rw [← hmap,integral_map h.measurable hf.aestronglyMeasurable]
    refine (integral_mono_ae hY ((hi₁.add h.graph.defect.integrable).const_mul _) hle).trans_eq ?_
    rw [integral_const_mul,integral_add' hi₁ h.graph.defect.integrable]
    simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,h.mass,
      ENNReal.toReal_ofReal hv]
  have hJ : 0 ≤ (∫ z in h.S, h.graph.J z) :=
    integral_nonneg_of_ae h.graph.defect.nonneg
  have hjd : (∫ z in h.S, h.graph.J z) ≤ h.d := by
    linarith only [h.graph.total,h.graph.defect.inverse_nonneg]
  have hbd := hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hjd) hA)
  have ht := h.graph.total
  change (Model.perimeter h.E).toReal - (∫ y in h.E, f y) +
    (∫ z in h.S, h.graph.J z) = h.d at ht
  linarith only [ht,hJ,hbd]

/-- The constant is chosen before the source, target, and calibrated
transport. In particular the zero loss case is included, and no
obstruction to a different estimate is used. -/
theorem uniform_near
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (M : ℝ) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ (h : NearbyGraph K v c M ρ),
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) →
        h.trunc u ≤ L * h.d := by
  obtain ⟨x,a,ha,hball⟩ := signed_inner_ball hn hm.1
  obtain ⟨r,hr⟩ := (signed_sublevel_compact hn hm.1 1).isBounded.subset_closedBall 0
  let η (j : ℕ) := min a (1 / (j+1:ℝ))
  have hη (j) : 0 < η j := lt_min ha (by positivity)
  have hu (j) : η j ≤ 1 := (min_le_right _ _).trans
    ((div_le_iff₀ (by positivity : (0:ℝ) < j+1)).mpr (by simp))
  have ht : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun j => (hη j).le) (fun _ => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra hfail
  have bad (j : ℕ) : ∃ (h : NearbyGraph K v c M (η j)) (u : Model.X n),
      (∀ z, h.trunc u ≤ h.trunc z) ∧
      (j+1:ℝ) * h.d < h.trunc u := by
    by_contra! hnone
    exact hfail ⟨η j,j+1,hη j,by positivity,fun h u hmin => hnone h u hmin⟩
  choose w u hmin hbad using bad
  have hlim : Tendsto (fun j => (w j).d) atTop (𝓝 0) := by
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul v
    rw [mul_zero] at hlim
    refine squeeze_zero (fun j => (w j).nonnegative) ?_ hlim
    intro j
    rw [mul_one_div, le_div_iff₀ (by positivity),mul_comm]
    exact (hbad j).le.trans ((w j).trunc_le hv.le _)
  have hr' (j) : (w j).S ⊆ closedBall 0 r :=
    fun _ hy => hr (le_trans ((w j).upper hy) (hu j))
  have hηa (j) : η j ≤ a := min_le_left _ _
  have hi (j) : closedBall x a ⊆ (w j).S :=
    fun _ hy => (w j).lower (le_trans (hball hy) (neg_le_neg (hηa j)))
  have hp (j) : (Model.perimeter (w j).E).toReal ≤
      v + perimeterFactor a M c * (v + v) := by
    have hd : (w j).d ≤ v := by
      linarith only [(hbad j).le.trans ((w j).trunc_le hv.le _),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (w j).nonnegative]
    exact ((w j).perimeter_bound hn hv.le hc (hu j) ha (hi j)).trans
      (add_le_add hd (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (abs_nonneg _)))
  obtain ⟨b,B',C,D,hb,hB,hdata⟩ := frequent_aligned_stationary
    (S := fun j => (w j).S) (E := fun j => (w j).E)
    (f := fun j => (w j).f) (b₀ := fun j => (w j).b)
    (u := fun j => (w j).graph.u) (δ := fun j => (w j).graph.δ)
    (L₀ := fun j => (w j).graph.L) (L := fun j => (w j).graph.C)
    (R := fun j => (w j).graph.R) (φ := fun j => (w j).graph.φ)
    (Φ := fun j => (w j).graph.Φ) (ψ := fun j => (w j).graph.ψ)
    (H := fun j => (w j).graph.V) (U := fun j => (w j).graph.U)
    (J := fun j => (w j).graph.J) (A := 1) hn hv hg hm (fun j => (w j).stationary)
    ht (fun j => (hη j).le) (fun j => (w j).lower) (fun j => (w j).upper)
    (fun j => (w j).graph.supports) (fun j => ⟨(w j).graph.positive,(w j).graph.unit⟩)
    (squeeze_zero (fun j => (w j).graph.positive.le) (fun j => (w j).graph.scale) ht)
    (fun j => (w j).graph.transport) (fun j => (w j).target) hp hlim
    (fun j => (w j).graph.lip) (fun j => (w j).bounded)
    (fun j => (w j).graph.defect) (fun j => (w j).graph.total)
    (fun j => (w j).convex) (fun j => (w j).bound) hr' ha hi hc
    (fun j => (w j).chord) (fun j => (w j).graph.cost.trans (hu j))
  obtain ⟨j₀,hj₀⟩ := exists_nat_gt (collarTruncBound b B' C D)
  obtain ⟨j,hj,hlarge⟩ := (hdata.and_eventually (eventually_ge_atTop j₀)).exists
  change HasAlignedCollarData (w j).S (w j).forward (w j).d b B' C D at hj
  obtain ⟨t,y,X,E,V,S,d,hV,hp',hi',hc',hd,hbd,hpos,htest,hmi,hmean⟩ := hj
  have hy : AEMeasurable (fun x => (w j).forward x + t) (volume.restrict (w j).S) :=
    (w j).measurable.add aemeasurable_const
  obtain ⟨z,_,hz⟩ := collar_trunc_minimum (w j).stationary.1.1.measure_ne_top hV hy
    hp' hi' hc' hb hB (w j).nonnegative hd hbd hpos htest hmi hmean (-t)
  simp only [add_neg_cancel_right] at hz
  have hL : collarTruncBound b B' C D ≤ (j:ℝ)+1 := by
    have hj' : (j₀:ℝ) ≤ j := by exact_mod_cast hlarge
    linarith
  exact (hbad j).not_ge ((hmin j z).trans
    (hz.trans (mul_le_mul_of_nonneg_right hL (w j).nonnegative)))

/-- Exact reduced loss of the regularized transport. The adjugate trace
equals the inverse trace almost everywhere by the unit determinant. -/
def exactTrace (h : NearbyGraph K v c M η) : Model.X n → ℝ :=
  let p := slope (envelope h.S) h.graph.u h.graph.δ
  weightedInverseTrace p h.graph.V
    (fun x => (height (envelope h.S) h.graph.δ x * W (p x))⁻¹)

def loss (h : NearbyGraph K v c M η) : ℝ :=
  inverseLoss h.E h.graph.ψ h.graph.U + ∫ x in h.S, h.exactTrace x

/-- Tighten the integrable budget to the actual weighted inverse trace.
No transport, potential, source, target or regularization scale changes. -/
theorem exact_defect (h : NearbyGraph K v c M η) :
    let p := slope (envelope h.S) h.graph.u h.graph.δ
    TransportDefect h.S h.E p h.graph.Φ h.graph.ψ h.graph.V h.graph.U
      (fun x => (height (envelope h.S) h.graph.δ x * W (p x))⁻¹) h.exactTrace := by
  intro p
  obtain ⟨hp,hb⟩ := envelope_weight_ae h.stationary.1.1 h.graph.positive
    h.graph.lip h.graph.supports
  obtain ⟨hi,hj,_,_⟩ := h.graph.defect.trace_integral h.graph.transport hp hb
  refine ⟨h.graph.defect.inverse_integrable,h.graph.defect.inverse_nonneg,hi,
    hj.mono (fun _ hx => hx.1),?_⟩
  filter_upwards [h.graph.defect.controls,h.graph.transport.identities] with x hx hy
  obtain ⟨Q,hq₁,hq₂,hq₃,hl,_⟩ := hx
  refine ⟨Q,hq₁,hq₂,hq₃,hl,?_⟩
  have he := adjTrace_eq_inverse hy.2.1 hq₂
  unfold exactTrace weightedInverseTrace
  simp only [p,he,Model.X,finrank_euclideanSpace_fin,le_refl]

def exactGraph (h : NearbyGraph K v c M η) : NearbyGraph K v c M η :=
  { h with
    d := h.loss
    graph := { h.graph with J := h.exactTrace, defect := h.exact_defect, total := rfl } }

theorem loss_bounds (h : NearbyGraph K v c M η) :
    0 ≤ h.loss ∧ h.loss ≤ h.d := by
  obtain ⟨_,_,_,h'⟩ := h.graph.defect.envelope_losses h.stationary.1.1
    h.graph.positive h.graph.lip h.graph.supports h.graph.transport
  exact ⟨h.exactGraph.nonnegative,h'.trans_eq h.graph.total⟩

/-- The constant is uniform over the neighborhood, before the choice of
target or map. The right hand side is independent of any auxiliary budget. -/
theorem uniform_trace
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (M : ℝ) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ (h : NearbyGraph K v c M ρ),
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) → h.trunc u ≤ L * h.loss := by
  obtain ⟨ρ,L,hρ,hL,ht⟩ := uniform_near hn hv hg hm hc M
  exact ⟨ρ,L,hρ,hL,fun h => ht h.exactGraph⟩

/-- Enlarge the allowed neighborhood while preserving the transport exactly. -/
def enlarge (h : NearbyGraph K v c M η) {ρ : ℝ} (hη : η ≤ ρ) :
    NearbyGraph K v c M ρ :=
  { h with
    lower := fun _ hx => h.lower (le_trans hx (neg_le_neg hη))
    upper := fun _ hx => le_trans (h.upper hx) hη
    graph := { h.graph with
      scale := h.graph.scale.trans hη
      cost := h.graph.cost.trans hη } }

/-- A single eventual constant valid for every choice of minimizing shifts
in a sequence. Zero losses do not need to be separated out. -/
theorem eventual_truncation
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {e : ℕ → ℝ}, Tendsto e atTop (𝓝 0) →
      ∀ w : ∀ j, NearbyGraph K v c M (e j), ∀ᶠ j in atTop, ∀ u,
        (∀ z, (w j).trunc u ≤ (w j).trunc z) → (w j).trunc u ≤ L * (w j).loss := by
  obtain ⟨ρ,L,hρ,hL,h⟩ := uniform_trace hn hv hg hm hc M
  refine ⟨L,hL,?_⟩
  intro e he w
  filter_upwards [he.eventually_le_const hρ] with j hj
  exact h ((w j).enlarge hj)

/-- Full-sequence convergence of the truncated costs. -/
theorem trunc_tendsto {e : ℕ → ℝ} (w : ∀ j, NearbyGraph K v c M (e j))
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (he : Tendsto e atTop (𝓝 0))
    (hd : Tendsto (fun j => (w j).loss) atTop (𝓝 0))
    {u : ℕ → Model.X n} (hu : ∀ j z, (w j).trunc (u j) ≤ (w j).trunc z) :
    Tendsto (fun j => (w j).trunc (u j)) atTop (𝓝 0) := by
  obtain ⟨L,_,hL⟩ := eventual_truncation hn hv hg hm hc M
  have hlim := hd.const_mul L
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun j => integral_nonneg fun _ =>
      le_min zero_le_one (sq_nonneg _)
  · filter_upwards [hL he w] with j hj
    exact hj _ (hu j)

theorem source_excess {e : ℕ → ℝ} (w : ∀ j, NearbyGraph K v c M (e j))
    (hn : 1 ≤ n) (hk : Model.body K) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun j => volume.real ((w j).S \ K)) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := he.bddAbove_range
  have hsub (j) : (w j).S ⊆ {z | signedSupport K z ≤ b} :=
    fun _ hx => le_trans ((w j).upper hx) (hb (mem_range_self j))
  have hae := signed_sandwich_ae (S := fun j => (w j).S) hn hk he
    (fun j => (w j).lower) (fun j => (w j).upper)
  have hs := collar_symmDiff_tendsto (S := fun j => (w j).S)
    hn hk (fun j => (w j).stationary.1.1) hsub hae
  have hs' : Tendsto (fun j => volume ((w j).S \ K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun _ => ?_)
    exact measure_mono (fun _ hx => Or.inl hx)
  simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs'

/-- Whole-sequence convergence in measure for every choice of minimizing
translation. The conclusion uses the same sign and same minimizer as the
cost, with no recentering by a second family of vectors. -/
theorem aligned_tendsto {e : ℕ → ℝ} (w : ∀ j, NearbyGraph K v c M (e j))
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (he : Tendsto e atTop (𝓝 0))
    (hd : Tendsto (fun j => (w j).loss) atTop (𝓝 0))
    {u : ℕ → Model.X n} (hu : ∀ j z, (w j).trunc (u j) ≤ (w j).trunc z) :
    Tendsto (fun j => volume (symmDiff ((fun x => x + -u j) '' (w j).E) K))
      atTop (𝓝 0) := by
  let D := fun j => (fun x => x + -u j) '' (w j).E
  let T := fun j x => (w j).forward x - u j
  have hd' (j) : MeasurableSet (D j) :=
    (MeasurableEquiv.addRight (-u j)).measurableEmbedding.measurableSet_image'
      (w j).target.2.1.1
  have hv' (j) : volume (D j) = volume K :=
    (volume_translated (w j).target.2.1.1 _).trans ((w j).target.2.2.trans hm.2.1.symm)
  have ht (j) : AEMeasurable (T j) (volume.restrict (w j).S) :=
    (w j).measurable.sub aemeasurable_const
  have hp (j) : (volume.restrict (w j).S).map (T j) = volume.restrict (D j) := by
    have hq : Measurable (fun x => x + -u j) := measurable_id.add_const _
    have hY : (volume.restrict (w j).S).map (w j).forward = volume.restrict (w j).E :=
      (w j).graph.transport.push
    exact (AEMeasurable.map_map_of_aemeasurable hq.aemeasurable (w j).measurable).symm.trans
      (by rw [hY]; exact volume_restrict_translation (w j).target.2.1.1 _)
  have hcost : Tendsto (fun j => ∫ x in (w j).S, min 1 (‖T j x - x - 0‖^2))
      atTop (𝓝 0) := by
    have hsub (j x) : T j x - x - 0 = (w j).forward x - x - u j := by
      unfold T
      abel
    simp_rw [hsub]
    exact trunc_tendsto w hn hv hg hm hc he hd hu
  simpa only [add_zero,image_id',D] using translated_symmDiff_tendsto_of_trunc
    (A := fun j => (w j).S) hn hm.1 (fun j => (w j).stationary.1.1.measure_ne_top)
    hd' hv' ht hp (source_excess w hn hm.1 he) hcost

end NearbyGraph
end Crossing.Contact
end
