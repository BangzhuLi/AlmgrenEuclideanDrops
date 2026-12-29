module

public import Frontier.WeakCover
public import Frontier.WeakLink
public import Frontier.WeakChart
public import Frontier.WeakWitness
public import Frontier.WeakInteriorApprox

@[expose] public section



/-! A local chart is centered at the test ball, whereas the median
uses a common translation. The correction is a constant vector on E
with boundary cost controlled by the same inverse defect. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis

variable {n : ℕ} {K E V : Set (Model.X n)} {D : Model.X n → Model.X n}
  {j h ψ : Model.X n → ℝ} {r d s L c b : ℝ} {a z : Model.X n}

theorem WeakInverse.bounded_indicator (hD : WeakInverse K E r d D j h ψ)
    (hr : K ⊆ closedBall 0 r) (he : Bornology.IsBounded E) (hm : MeasurableSet E)
    (a : Model.X n) :
    ∃ B : ℝ, ∀ᵐ y ∂volume, ‖E.indicator (fun t => D t+a) y‖ ≤ B := by
  obtain ⟨R,hR⟩ := he.exists_norm_le
  refine ⟨|r|+|R|+‖a‖,?_⟩
  filter_upwards [(ae_restrict_iff' hm).mp hD.inside] with y hy
  by_cases h : y ∈ E
  · rw [indicator_of_mem h]
    have hk : ‖y + D y‖ ≤ r := mem_closedBall_zero_iff.mp (hr (hy h))
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [show D y = (y+D y)-y by abel]
    exact (norm_sub_le _ _).trans (add_le_add (hk.trans (le_abs_self _))
      ((hR _ h).trans (le_abs_self _)))
  · rw [indicator_of_notMem h,norm_zero]
    positivity

/-- Offset correction in the physical coordinates. -/
theorem QuadraticWeakTest.change_center
    (ht : QuadraticWeakTest V (E.indicator (fun y => D y+z)) b)
    (hm : MeasurableSet E) (hD : Measurable D)
    (hbound : ∃ B : ℝ, ∀ᵐ y ∂volume, ‖E.indicator (fun t => D t+z) y‖ ≤ B)
    (hc : 0 < c) (hcut : ∀ X, Model.test X V → c * (∫ y in E, traceDiv X y) ≤ d)
    (a : Model.X n) :
    QuadraticWeakTest V (E.indicator (fun y => D y+a))
      (b + (1+‖a-z‖)/c * d) := by
  intro f hf hcf hs h1 v w hv hw
  obtain ⟨B,hB⟩ := hbound
  have hz : Measurable (E.indicator (fun y => D y+z)) :=
    (hD.add measurable_const).indicator hm
  have hi := weak_pairing_integrable hz hB hf hcf v hw
  have h := ht f hf hcf hs h1 v w hv hw
  obtain ⟨hj,_,hcost⟩ := boundary_directional_pairing (Z := fun _ => a-z)
    hc one_pos (show 0 < 1+‖a-z‖ by positivity) hcut hf hcf hs h1 contDiff_const
    (fun _ _ => le_add_of_nonneg_left zero_le_one) hv hw
  simp only [fderiv_const_apply,_root_.zero_apply,inner_zero_left,mul_zero,
    integral_zero,add_zero,one_mul] at hcost
  have heq : (fun y => fderiv ℝ f y v * inner ℝ (E.indicator (fun t => D t+a) y) w) =
      fun y => fderiv ℝ f y v * inner ℝ (E.indicator (fun t => D t+z) y) w +
        E.indicator (fun t => fderiv ℝ f t v * inner ℝ (a-z) w) y := by
    ext y
    by_cases hy : y ∈ E
    · simp only [indicator_of_mem hy,inner_add_left,inner_sub_left]
      ring
    · simp [hy]
  rw [heq,integral_add hi ((integrable_indicator_iff hm).mpr hj),integral_indicator hm]
  exact (abs_add_le _ _).trans ((add_le_add h hcost).trans_eq (by ring))

#print axioms WeakInverse.bounded_indicator
#print axioms QuadraticWeakTest.change_center

end Crossing.Contact
end


/-! A finite family of balls chosen in the fixed translated coordinates.
The radii, centers and resulting weak-test cost are independent of the
physical inverse graph and of the translating vector. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis

variable {n : ℕ} {K E V Ω : Set (Model.X n)} {D X : Model.X n → Model.X n}
  {j h ψ : Model.X n → ℝ} {r d L c A B : ℝ} {a : Model.X n}

structure InteriorSlopeCover (V Ω : Set (Model.X n)) where
  centers : Finset (Model.X n)
  rad : Model.X n → ℝ
  pos : ∀ z ∈ centers, 0 < rad z
  inside : ∀ z ∈ centers, ball z (rad z) ⊆ Ω
  covered : V ⊆ ⋃ z ∈ centers, ball z (rad z / 2)

/-- The entire limiting geometry is used only to make this choice.
No convexity or regularity of the boundary of V is needed. -/
theorem exists_interiorSlopeCover (hb : Bornology.IsBounded V)
    (ho : IsOpen Ω) (hs : closure V ⊆ Ω) : Nonempty (InteriorSlopeCover V Ω) := by
  classical
  have hr (z : Model.X n) : ∃ s : ℝ, 0 < s ∧ (z ∈ closure V → ball z s ⊆ Ω) := by
    by_cases hz : z ∈ closure V
    · obtain ⟨s,hp,hb'⟩ := Metric.isOpen_iff.mp ho z (hs hz)
      exact ⟨s,hp,fun _ => hb'⟩
    · exact ⟨1,one_pos,fun h => (hz h).elim⟩
  choose s hp hi using hr
  obtain ⟨t,ht,htf,hc⟩ := hb.isCompact_closure.elim_finite_subcover_image (b := closure V)
    (c := fun z => ball z (s z/2)) (fun _ _ => isOpen_ball)
    (fun z hz => mem_iUnion₂.mpr ⟨z,hz,mem_ball_self (half_pos (hp z))⟩)
  refine ⟨htf.toFinset,s,fun z _ => hp z,
    fun z hz => hi z (ht (htf.mem_toFinset.mp hz)),?_⟩
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hc (subset_closure hy))
  exact mem_iUnion₂.mpr ⟨z,htf.mem_toFinset.mpr hz,hzy⟩

def InteriorSlopeCover.cost (P : InteriorSlopeCover V Ω) (r L c A B : ℝ) : ℝ :=
  ∑ z : P.centers, (weakBoundaryCost n r (P.rad z) L c A B + (1+‖z.val‖)/c)

/-- Apply overlapping tests to one and the same inverse. The constant
offsets z between the local and global centers cost at most (1+‖z‖)d/c
on each chart. In particular they do not cost a term proportional to
the translating vector a. -/
theorem InteriorSlopeCover.aligned_test (P : InteriorSlopeCover V Ω)
    (hr : K ⊆ closedBall 0 r) (he : Bornology.IsBounded E) (hm : MeasurableSet E)
    (hD : BoundaryInverse K E r d D j h ψ) (hX : ∀ t, X t = t + D t)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htail : ∀ᵐ y ∂volume.restrict E, ‖gradient ψ y‖ ≤ L → h y ≤ A + B * j y)
    (hb : ∀ y ∈ Ω, ‖gradient ψ (y+a)‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1)
    (hcut : ∀ (z : Model.X n) (s : ℝ), 0 < s →
      (∀ y ∈ ball z s, ‖gradient ψ y‖ ≤ L) →
      ∀ Y, Model.test Y (ball z (s/2)) → c * (∫ y in E, traceDiv Y y) ≤ d) :
    QuadraticWeakTest V (((fun y => y+a) ⁻¹' E).indicator (fun y => y-X (y+a)))
      (P.cost r L c A B * d) := by
  classical
  let W₀ := (fun y => y-a) ⁻¹' V
  let U := fun z : P.centers => ball (z.val+a) (P.rad z/2)
  let b := fun z : P.centers =>
    (weakBoundaryCost n r (P.rad z) L c A B + (1+‖z.val‖)/c) * d
  have hcov : W₀ ⊆ ⋃ z : P.centers, U z := by
    intro y hy
    have hy' : y-a ∈ V := hy
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (P.covered hy')
    refine mem_iUnion.mpr ⟨⟨z,hz⟩,?_⟩
    change dist y (z+a) < P.rad z / 2
    rw [dist_eq_norm,show y-(z+a) = y-a-z by abel,← dist_eq_norm]
    exact hyz
  have htest (z : P.centers) :
      QuadraticWeakTest (U z) (E.indicator (fun y => D y+a)) (b z) := by
    have hs := P.pos z z.property
    have hloc (y) (hy : y ∈ ball (z.val+a) (P.rad z)) : ‖gradient ψ y‖ ≤ L := by
      have hy' : y - a ∈ ball z.val (P.rad z) := by
        rw [mem_ball,dist_eq_norm,show y-a-z.val = y-(z.val+a) by abel,← dist_eq_norm]
        exact hy
      simpa only [sub_add_cancel] using hb _ (P.inside z z.property hy')
    have ht := hD.quadraticWeakTest hm hs hloc hc hmargin (B := B) hA
      (hD.weak.cost.const_mul B)
      (hD.weak.pos.mono (fun _ hy => mul_nonneg hB hy))
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hD.weak.small hB)
      (U := U z)
      (htail.mono (fun y hy h => hy (hloc y (ball_subset_ball (half_le_self hs.le) h))))
      Subset.rfl
    have hh := ht.change_center hm hD.weak.meas
      (hD.weak.bounded_indicator hr he hm _) hc (hcut _ _ hs hloc) a
    unfold b
    rw [add_mul]
    rw [show a-(z.val+a) = -z.val by abel, norm_neg] at hh
    exact hh
  obtain ⟨M,hM⟩ := hD.weak.bounded_indicator hr he hm a
  have hχ : Measurable (E.indicator (fun y => D y+a)) :=
    (hD.weak.meas.add measurable_const).indicator hm
  have h := (QuadraticWeakTest.of_finite_cover (U := U) (d := b) hχ hM (fun _ => isOpen_ball) hcov htest)
    |>.align_inverse hX
  have hW₀ : (fun y => y+a) ⁻¹' W₀ = V := by ext; simp [W₀]
  rw [hW₀] at h
  unfold cost
  rw [Finset.sum_mul]
  exact h

#print axioms exists_interiorSlopeCover
#print axioms InteriorSlopeCover.aligned_test

end Crossing.Contact
end




/-! A uniform compact-core weak estimate on the true inverse graph.
One chart family works for every translating vector and every positive
regularization parameter up to one. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E V Ω : Set (Model.X n)} {u : Model.X n → Model.X n}
    {φ Φ ψ J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {C R L₀ : ℝ≥0} {r d δ ρ L c κ : ℝ} {a x y : Model.X n}

theorem InteriorSlopeCover.aligned_on_graph (P : InteriorSlopeCover V Ω)
    (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hl : LipschitzOnWith L₀ u K) (hs : Supports (envelope K) u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U C R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hρ : 0 < ρ) (hlow : LowerChartOn K (slope (envelope K) u δ) L ρ)
    (hb : ∀ y ∈ Ω, ‖gradient ψ (y+a)‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1) :
    ∃ T : Model.X n → Model.X n, LipschitzWith (extensionScale n r) T ∧
      LeftInvOn T (slope (envelope K) u δ) K ∧
      BoundaryInverse K E r d (fun y => T (gradient ψ y)-y)
        (fun y => J (T (gradient ψ y))) (fun y => inverseCost (gradient ψ y) (U y)) ψ ∧
      QuadraticWeakTest V
        (((fun y => y+a) ⁻¹' E).indicator (fun y => y-T (gradient ψ (y+a))))
        (P.cost r L c (n/ρ) (slopeFactor r L/ρ) * d) := by
  obtain ⟨T,hT,hinv,hD⟩ := boundary_inverse_on_graph hk hr he hf hl hs hδ hδ' ht hd hdef
  refine ⟨T,hT,hinv,hD,?_⟩
  let p := slope (envelope K) u δ
  let β := fun x => (height (envelope K) δ x * W (p x))⁻¹
  obtain ⟨_,_,_,_,_,_,_,_,_,hlip⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hs hl
  have hβ (x) (hx : x ∈ K) (hpx : ‖p x‖ ≤ L) : 0 < β x ∧ (β x)⁻¹ ≤ slopeFactor r L := by
    obtain ⟨hc',hW⟩ := envelope_weight_lower hk hr hδ hδ' hx hpx
    exact ⟨hc'.trans_le hW, by simpa only [slopeFactor,β,p,inv_inv] using inv_anti₀ hc' hW⟩
  have ha := envelope_slope_antilipschitz hk hr hs hδ hδ'
  have htrace := hd.chart_trace ht hk hlip.continuousOn hT hinv ha hρ hlow hβ
  let B := slopeFactor r L/ρ
  have hB : 0 ≤ B := by unfold B slopeFactor; positivity
  refine P.aligned_test hr he hf.1 hD (X := fun t => T (gradient ψ t))
    (fun _ => by abel) (by positivity) hB htrace hb hc hmargin ?_
  intro z s hs' hloc Y hY
  have hge : 0 ≤ ∫ x in K, J x := integral_nonneg_of_ae hd.nonneg
  have hle : inverseLoss E ψ U ≤ d := (le_add_of_nonneg_right hge).trans_eq hdef
  exact (inverse_loss_controls_test he hf ht.backward.1 ht.backward.2 ht.inverse_hessian.2
    hs' hloc hc hmargin hY).trans hle

#print axioms InteriorSlopeCover.aligned_on_graph

end Crossing.Contact
end



/-! Pass the compact-core estimate on the common graph directly to
the existing approximation interface used by the collar argument. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E V V₀ Ω : Set (Model.X n)} {u : Model.X n → Model.X n}
    {φ Φ ψ J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {C R L₀ : ℝ≥0} {r d δ ρ L c κ M : ℝ} {a x y : Model.X n}

theorem InteriorSlopeCover.gradient_on_graph (P : InteriorSlopeCover V Ω)
    (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hl : LipschitzOnWith L₀ u K) (hs : Supports (envelope K) u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U C R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hρ : 0 < ρ) (hlow : LowerChartOn K (slope (envelope K) u δ) L ρ)
    (hb : ∀ y ∈ Ω, ‖gradient ψ (y+a)‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1)
    (ho : IsOpen V) (hi : closure V₀ ⊆ V) (hv : MeasurableSet V₀)
    (hM : 0 ≤ M) (hV : ∀ z ∈ V, ‖z‖ ≤ M) :
    ∃ T : Model.X n → Model.X n, LipschitzWith (extensionScale n r) T ∧
      LeftInvOn T (slope (envelope K) u δ) K ∧
      BoundaryInverse K E r d (fun y => T (gradient ψ y)-y)
        (fun y => J (T (gradient ψ y))) (fun y => inverseCost (gradient ψ y) (U y)) ψ ∧
      InteriorGradientApprox V₀
        (((fun y => y + -a) '' E).indicator (fun y => y-T (gradient ψ (y+a))))
        (M+r) 1 (weakMixedFactor n * P.cost r L c (n/ρ) (slopeFactor r L/ρ)) 0 d := by
  obtain ⟨T,hT,hinv,hD,hq⟩ := P.aligned_on_graph hk hr he hf hl hs hδ hδ' ht hd
    hdef hρ hlow hb hc hmargin
  refine ⟨T,hT,hinv,hD,?_⟩
  let X := fun z => T (gradient ψ z)
  have hX : Measurable X := hT.continuous.measurable.comp (gradient_measurable ψ)
  have hx' : ∀ᵐ z ∂volume.restrict E, ‖X z‖ ≤ r := by
    filter_upwards [hD.weak.inside] with z hz
    rw [show z + (T (gradient ψ z) - z) = X z by unfold X; abel] at hz
    exact mem_closedBall_zero_iff.mp (hr hz)
  have hm := (measurePreserving_add_right volume a).restrict_preimage hf.1
  have hxa : ∀ᵐ z ∂volume.restrict ((fun z => z+a) ⁻¹' E), ‖X (z+a)‖ ≤ r := by
    rw [← hm.map_eq] at hx'
    exact ae_of_ae_map hm.measurable.aemeasurable hx'
  have hE : (fun y => y + -a) '' E = (fun y => y+a) ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
    · intro hy
      exact ⟨y+a,hy,by simp⟩
  have hvb : Bornology.IsBounded V₀ :=
    (isBounded_closedBall (x := (0 : Model.X n)) (r := M)).subset
      (fun z hz => mem_closedBall_zero_iff.mpr (hV z (hi (subset_closure hz))))
  obtain ⟨x,hx⟩ := hk.2.2
  have hr0 : 0 ≤ r := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (hr (interior_subset hx)))
  rw [hE]
  exact aligned_interiorGradientApprox_of_weakTest (X := X)
    (C := P.cost r L c (n/ρ) (slopeFactor r L/ρ)) hq le_rfl ho hi hvb hv
    (hf.1.preimage (measurable_id.add_const a)) hX hM hr0 hV hxa

#print axioms InteriorSlopeCover.gradient_on_graph

end Crossing.Contact
end
