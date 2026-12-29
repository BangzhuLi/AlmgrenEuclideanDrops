module

public import Frontier.GraphColumns
public import Frontier.GraphDQMean

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped ContDiff
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V : X → Y} {r : ℝ} {k : ℕ}

theorem interiorJet_of_C2 (hv : ContDiffOn ℝ 2 V (ball 0 r)) : InteriorJet V r := by
  have h1 := hv.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  refine ⟨h1,?_⟩
  intro s hs
  have hd : ContDiffOn ℝ 1 (fderiv ℝ V) (closedBall 0 s) :=
    (hv.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).mono
      (closedBall_subset_ball hs)
  obtain ⟨L,hL⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  let M := max L (3*(K : ℝ))
  have hM : 0 ≤ M := (show 0 ≤ 3*(K:ℝ) by positivity).trans (le_max_right _ _)
  have hbound (x) (hx : x ∈ ball (0:X) s) (y) (hy : y ∈ ball (0:X) s)
      (a : ℝ) (ha : 0 ≤ a) (hh : ‖y-x‖ ≤ 3*a) :
      ‖fderiv ℝ V y-fderiv ℝ V x‖ ≤ M*a := by
    rw [← dist_eq_norm] at hh ⊢
    refine (hK.dist_le_mul _ (ball_subset_closedBall hy) _ (ball_subset_closedBall hx)).trans ?_
    exact (mul_le_mul_of_nonneg_left hh (NNReal.coe_nonneg _)).trans
      ((show (K:ℝ)*(3*a) = 3*(K:ℝ)*a by ring).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ha))
  refine ⟨M,hM,?_,?_,?_,?_⟩
  · intro x hx
    exact (h1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hs.le hx))
  · exact fun x hx => (hL _ (ball_subset_closedBall hx)).trans (le_max_left _ _)
  · intro x hx y hy t ht ht1 hxy
    apply hbound _ hx _ hy _ (by positivity)
    linarith only [hxy,pow_le_pow_of_le_one ht.le ht1 (by decide : 7 ≤ 8),
      show 0 ≤ t^7 by positivity]
  intro x hx y hy t ht ht1 hxy
  apply hbound _ hx _ hy _ (by positivity)
  linarith only [hxy,pow_le_pow_of_le_one ht.le ht1 (by decide : 3 ≤ 4)]

theorem graphLevel_of_extra (hv : ContDiffOn ℝ (((k : ℕ∞ω)+1)+1) V (ball 0 r)) :
    GraphLevel V r k := by
  induction k generalizing V with
  | zero =>
    rw [GraphLevel]
    exact interiorJet_of_C2 (by simpa [one_add_one_eq_two] using hv)
  | succ k ih =>
    rw [GraphLevel]
    rw [Nat.cast_succ] at hv
    refine ⟨ih (hv.of_le (le_add_of_nonneg_right (by simp))),?_⟩
    intro e _
    apply ih
    exact (hv.fderiv_of_isOpen isOpen_ball le_rfl).clm_apply contDiffOn_const

variable {A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)} {W : X → X} {f : X → ℝ}

theorem graph_jet_step (hp : GraphPDE A W f (ball 0 r))
    (ha : InteriorJet A r) (hw : InteriorJet W r) (hf : InteriorJet f r) :
    ContDiffOn ℝ 2 W (ball 0 r) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨b,hb⟩ := exists_radial_unit (volume : Measure X)
  suffices h : ∀ e, ‖e‖ ≤ 1 → ContDiffOn ℝ 1 (graphColumn W e) (ball 0 r) by
    simpa [one_add_one_eq_two] using (graph_succ (m := 1) hw.1 (by simpa using h))
  intro e he x hx
  obtain ⟨s,hxs,hs⟩ := exists_between (mem_ball.mp hx)
  obtain ⟨d,hsd,hdr⟩ := exists_between hs
  obtain ⟨U,hU,hA⟩ := ha.2 _ hdr
  obtain ⟨M,hM,hV⟩ := hw.2 _ hdr
  obtain ⟨N,hN,hF⟩ := hf.2 _ hdr
  let J := U+M+N
  have hJ : 0 ≤ J := by unfold J; positivity
  have hs' : ball (0:X) d ⊆ ball 0 r := ball_subset_ball hdr.le
  have hpd : GraphPDE A W f (ball 0 d) := ⟨fun z hz => hp.symm _ (hs' hz),
    fun z hz => hp.equation _ (hs' hz),fun z hz => hp.frames _ (hs' hz)⟩
  have hc := graphDQ_contDiff (hV.grow (show M ≤ J by unfold J; linarith))
    (hA.grow (show U ≤ J by unfold J; linarith))
    (hF.grow (show N ≤ J by unfold J; linarith)) hJ he hpd hb hsd
  exact (hc.contDiffAt (isOpen_ball.mem_nhds (mem_ball.mpr hxs))).contDiffWithinAt

end Crossing.Contact
end
