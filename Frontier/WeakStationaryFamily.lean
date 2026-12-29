module

public import Frontier.WeakAtlasPatch
public import Frontier.WeakAtlasTrace
public import Frontier.CollarCore
public import Frontier.CollarAligned
public import Frontier.RealizedAlignment

@[expose] public section



/-! Nested interior domains on a fixed limiting body. A single finite
family survives throughout the approximation and alignment procedure. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {F : Set (Model.X n)} {T : ℝ}

theorem exists_nested_slope_cover (hn : 1 ≤ n) (hf : Model.body F) (hT : 0 < T) :
    ∃ (τ m : ℝ) (V₀ V Ω : Set (Model.X n)), 0 < τ ∧ τ ≤ T ∧
      {x | signedSupport F x ≤ -τ} ⊆ V₀ ∧ V₀.Nonempty ∧ Convex ℝ V₀ ∧
      IsOpen V₀ ∧ IsOpen V ∧ closure V₀ ⊆ V ∧
      0 ≤ m ∧ (∀ y ∈ V, ‖y‖ ≤ m) ∧
      IsCompact (closure Ω) ∧ closure Ω ⊆ interior F ∧ Nonempty (InteriorSlopeCover V Ω) := by
  obtain ⟨x,hx⟩ := hf.2.2
  have hneg : signedSupport F x < 0 := by
    have hh := (signedSupport_nonpos_iff hn hf).mpr (interior_subset hx)
    exact hh.lt_of_ne (fun h => ((signedSupport_zero_iff hn hf).mp h).2 hx)
  let τ := min T (-signedSupport F x)
  have ht : 0 < τ := lt_min hT (neg_pos.mpr hneg)
  let A := fun a : ℝ => {z | signedSupport F z < -a}
  have ho (a) : IsOpen (A a) := isOpen_lt (continuous_signedSupport hn hf) continuous_const
  have hs {a b : ℝ} (h : b < a) : closure (A a) ⊆ A b := by
    intro z hz
    have hh : signedSupport F z ≤ -a :=
      closure_minimal (fun _ hy => le_of_lt hy)
        (isClosed_le (continuous_signedSupport hn hf) continuous_const) hz
    exact hh.trans_lt (neg_lt_neg h)
  have hK {a : ℝ} (h : 0 < a) : closure (A a) ⊆ F :=
    (hs (a := a) (b := 0) h).trans (fun z hz => (signedSupport_nonpos_iff hn hf).mp
      ((show signedSupport F z < -0 from hz).le.trans_eq neg_zero))
  have hv := hK (show 0 < τ/4 by positivity)
  have hw := hK (show 0 < τ/8 by positivity)
  obtain ⟨m,hm⟩ := hf.1.isBounded.exists_norm_le
  have hm0 := (norm_nonneg x).trans (hm x (interior_subset hx))
  refine ⟨τ,m,A (τ/2),A (τ/4),A (τ/8),ht,min_le_left _ _,?_,⟨x,?_⟩,?_,
    ho _,ho _,hs (by linarith only [ht]),hm0,
    fun y hy => hm y (hv (subset_closure hy)),hf.1.of_isClosed_subset isClosed_closure hw,
    ?_,exists_interiorSlopeCover (hf.1.isBounded.subset (subset_closure.trans hv)) (ho _)
      (hs (by linarith only [ht]))⟩
  · exact fun z hz => (show signedSupport F z ≤ -τ from hz).trans_lt
      (show -τ < -(τ/2) by linarith only [ht])
  · change signedSupport F x < -(τ/2)
    linarith only [ht,show τ ≤ -signedSupport F x from min_le_right _ _]
  · simpa only [A,mem_univ,true_and] using (signedSupport_convex hn hf).convex_lt (-(τ/2))
  · have h := (collar_core_compact hn hf (show 0 < τ/16 by positivity)).2
    exact (hs (a := τ/8) (b := τ/16) (by linarith only [ht])).trans
      (fun z hz => h (show signedSupport F z ≤ -(τ/16) from
        (show signedSupport F z < -(τ/16) from hz).le))

#print axioms exists_nested_slope_cover

end Crossing.Contact
end




/-! From a single stationary approximant to the aligned collar estimate
without a tested inverse, smoothing budget, oscillation estimate or an
independent second choice of inverse as input. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E F V V₀ Ω : Set (Model.X n)} {u : Model.X n → Model.X n}
    {φ Φ ψ J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {C R L₀ : ℝ≥0} {r d δ L c b M A a τ m l : ℝ} {x t : Model.X n}

/-- All constants are independent of t and δ, and of the target
diameter. L₀ only enters the input condition L₀ δ² ≤ A. V₀ is the inner convex domain of the oscillation argument.
Its closure lies in the region V covered by the half balls. -/
theorem InteriorSlopeCover.aligned_stationary (P : InteriorSlopeCover V Ω)
    (hF : Model.body F) (hn : 1 ≤ n) (h : StationaryGeometry g K b)
    (hg : ConvexOn ℝ K g) (hm : ∀ y ∈ K, b - g y ≤ M)
    (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hreg : (L₀:ℝ) * δ^2 ≤ A)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U C R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (ha : 0 < a) (hi : closedBall x a ⊆ K)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hhi : K ⊆ {y | signedSupport F y ≤ τ})
    (hτ : τ ≤ collarWidth c a (collarStationaryBound a M A)) (hδ'' : δ^2 ≤ τ)
    (hsub : ∀ y ∈ Ω, ‖gradient ψ (y+t)‖ ≤ L)
    (hl' : 0 < l) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + l ≤ 1)
    (ho : IsOpen V) (hh : closure V₀ ⊆ V) (hv : IsOpen V₀)
    (hcv : Convex ℝ V₀) (hnv : V₀.Nonempty)
    (hm' : 0 ≤ m) (hV : ∀ z ∈ V, ‖z‖ ≤ m)
    (hcore : ∀ᵐ y ∂volume.restrict K, y ∈ {v | signedSupport F v ≤ -τ} →
      gradient Φ (slope (envelope K) u δ y) + -t ∈ V₀) :
    let ρ := (collarStationaryBound a M A)⁻¹
    let p := slope (envelope K) u δ
    let C₀ := collarStationaryBound a M A
    let G₀ := weakMixedFactor n * P.cost r L l (n/ρ) (slopeFactor r L/ρ)
    HasAlignedCollarData K (gradient Φ ∘ p) d (W (1/(2*c)))⁻¹ (4*C₀)
      (weightedCollarScale n c r a C₀)
      (4 * mixedPoincareConstant n m (m+r) * ((1^2+1)*G₀ + 0)) := by
  have htr := collar_stationary_trace hn h hg hm hu hl hδ hreg ha hi
  have hC : 0 < collarStationaryBound a M A := by unfold collarStationaryBound; positivity
  have hlow := lowerChartOn_of_source_trace h.1 hr hu hl hδ hδ' hC htr L
  have hx := hi (mem_closedBall_self ha.le)
  have hr0 : 0 ≤ r := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (hr hx))
  obtain ⟨T,hT,hinv,_,hgrad⟩ := P.gradient_on_graph h.1 hr he hf hl hu hδ hδ'
    ht hd hdef (inv_pos.mpr hC) hlow
    hsub hl' hmargin ho hh hv.measurableSet hm' hV
  exact aligned_collar_of_stationary hF hn h hg hm hr hu hl hc hch hδ hδ'
    hreg ht hd ha hi he hf hdef hhi hτ hδ'' hf.1 hT.continuous.measurable hinv
    hv hcv hnv hm' (fun z hz => hV z (hh (subset_closure hz))) (add_nonneg hm' hr0)
    zero_le_one t hcore hgrad

#print axioms InteriorSlopeCover.aligned_stationary

end Crossing.Contact
end




/-! Uniform aligned estimates for a sequence of stationary approximants.
No uniform bound on the diameter of the competitors, support-field
Lipschitz constants, or translating vectors is assumed. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K : Set (Model.X n)} {S E : ℕ → Set (Model.X n)}
    {u : ℕ → Model.X n → Model.X n}
    {φ Φ ψ J f : ℕ → Model.X n → ℝ} {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
    {L R L₀ : ℕ → ℝ≥0} {g : Model.X n → ℝ} {δ d η b₀ : ℕ → ℝ}
    {v B r c M A a : ℝ} {x : Model.X n}

theorem frequent_aligned_stationary
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hst : ∀ j, StationaryGeometry (f j) (S j) (b₀ j))
    (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hδ : ∀ j, δ j ∈ Ioc (0:ℝ) 1) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (ht : ∀ j, TransportConclusion volume (S j) (E j)
      (slope (envelope (S j)) (u j) (δ j)) (φ j) (Φ j) (ψ j) (H j) (U j) (L j) (R j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ B)
    (hd : Tendsto d atTop (𝓝 0))
    (hlip : ∀ j, LipschitzOnWith (L₀ j) (u j) (S j))
    (hbE : ∀ j, Bornology.IsBounded (E j))
    (hD : ∀ j, TransportDefect (S j) (E j) (slope (envelope (S j)) (u j) (δ j))
      (Φ j) (ψ j) (H j) (U j)
      (fun z => (height (envelope (S j)) (δ j) z *
        W (slope (envelope (S j)) (u j) (δ j) z))⁻¹) (J j))
    (hdef : ∀ j, inverseLoss (E j) (ψ j) (U j) + (∫ z in S j, J j z) = d j)
    (hcv : ∀ j, ConvexOn ℝ (S j) (f j)) (hM : ∀ j y, y ∈ S j → b₀ j - f j y ≤ M)
    (hr : ∀ j, S j ⊆ closedBall 0 r) (ha : 0 < a) (hi : ∀ j, closedBall x a ⊆ S j)
    (hc : 0 < c)
    (hch : ∀ j p w, Outer (S j) p w → ∀ y ∈ S j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hreg : ∀ j, (L₀ j:ℝ) * (δ j)^2 ≤ A) :
    ∃ b B' C D : ℝ, 0 < b ∧ 0 ≤ B' ∧ ∃ᶠ j in atTop,
      HasAlignedCollarData (S j)
        (gradient (Φ j) ∘ slope (envelope (S j)) (u j) (δ j)) (d j) b B' C D := by
  let p := fun j => slope (envelope (S j)) (u j) (δ j)
  obtain ⟨k,t,_,hk,_,_,_,_,_,hcompact⟩ :=
    realized_transport_alignment (P := p) hn hv hg hm (fun j => (hst j).1) hη hpos hlo hhi hu
      hδ (fun _ => rfl) ht hE hpE hd hlip hbE hD hdef
  let C₀ := collarStationaryBound a M A
  have hC : 0 ≤ C₀ := by unfold C₀ collarStationaryBound; positivity
  obtain ⟨τ,m,V₀,V,Ω,hτ,hτ',hcore,hne,hvc,hvo,ho,hcl,hm',hV,hcp,hsub,⟨P⟩⟩ :=
    exists_nested_slope_cover hn hm.1 (collarWidth_pos ha hc hC)
  obtain ⟨N,hN,hgrad⟩ := (hcompact _ hcp hsub).2.2.1
  obtain ⟨l,hl,hmargin⟩ := uniform_normal_margin n hN.le
  obtain ⟨hco,hcs⟩ := collar_core_compact hn hm.1 hτ
  have hlanding := collar_core_landing (A := S ∘ k)
    (T := fun j => gradient (Φ (k j)) ∘ p (k j)) (t := t) hco hvo hcore
    (hcompact _ hco hcs).2.2.2.2
  have hδsq : Tendsto (fun j => (δ (k j))^2) atTop (𝓝 0) := by
    simpa using (hδ₀.comp hk.tendsto_atTop).pow 2
  let ρ := C₀⁻¹
  let G₀ := weakMixedFactor n * P.cost r N l (n/ρ) (slopeFactor r N/ρ)
  refine ⟨(W (1/(2*c)))⁻¹,4*C₀,weightedCollarScale n c r a C₀,
    4 * mixedPoincareConstant n m (m+r) * ((1^2+1)*G₀+0),inv_pos.mpr (W_pos _),
    by positivity,?_⟩
  apply hk.tendsto_atTop.frequently
  apply Eventually.frequently
  filter_upwards [hgrad,hlanding,(hη.comp hk.tendsto_atTop).eventually (Iic_mem_nhds hτ),
    hδsq.eventually (Iic_mem_nhds hτ)] with j hj hland hjη hjδ
  have hψ (z) (hz : z ∈ Ω) : ‖gradient (ψ (k j)) (z+t j)‖ ≤ N :=
    gradient_norm_of_subgradient_bound (ht _).backward.1 hN.le
      (fun w hw => hj z (subset_closure hz) w (fun y _ => hw y))
  exact P.aligned_stationary hm.1 hn (hst (k j)) (hcv _) (hM _) (hr _) (hu _) (hlip _)
    hc (hch _) (hδ _).1 (hδ _).2 (hreg _) (ht _) (hD _) ha (hi _) (hbE _)
    (hE _).2.1 (hdef _) (fun y hy => le_trans (hhi _ hy) hjη) hτ' hjδ hψ hl hmargin
    ho hcl hvo hvc hne hm' hV hland

#print axioms frequent_aligned_stationary

end Crossing.Contact
end
