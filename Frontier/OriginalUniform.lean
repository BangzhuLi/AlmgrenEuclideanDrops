import Frontier.OriginalCollarJoin
import Frontier.SlopeCollar

/-! Uniformity for the original maps. No optimality of the limiting
body is required. The test fields use the existing mollifier sequence. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
namespace OriginalNearby
variable {n : ℕ} {K : Set (Model.X n)} {v c M : ℝ}

theorem uniform_near
    (hn : 1 ≤ n) (hv : 0 < v)
    (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w) (hvK : volume K = ENNReal.ofReal v)
    (hc : 0 < c) (M : ℝ) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ (h : OriginalNearby K v c M ρ),
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) →
        h.trunc u ≤ L * h.d := by
  obtain ⟨x,a,ha,hball⟩ := signed_inner_ball hn hk
  obtain ⟨r,hr⟩ := (signed_sublevel_compact hn hk 1).isBounded.subset_closedBall 0
  let η (j : ℕ) := min a (1 / (j+1:ℝ))
  have hη (j) : 0 < η j := lt_min ha (by positivity)
  have hu (j) : η j ≤ 1 := (min_le_right _ _).trans
    ((div_le_iff₀ (by positivity : (0:ℝ) < j+1)).mpr (by simp))
  have ht : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun j => (hη j).le) (fun _ => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra hfail
  have bad (j : ℕ) : ∃ (h : OriginalNearby K v c M (η j)) (u : Model.X n),
      (∀ z, h.trunc u ≤ h.trunc z) ∧
      (j+1:ℝ) * h.d < h.trunc u := by
    by_contra! hnone
    exact hfail ⟨η j,j+1,hη j,by positivity,fun h u hmin => hnone h u hmin⟩
  choose w u hmin hbad using bad
  have hlim : Tendsto (fun j => (w j).d) atTop (𝓝 0) := by
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul v
    rw [mul_zero] at hlim
    refine squeeze_zero (fun j => ((w j).nonnegative hn)) ?_ hlim
    intro j
    rw [mul_one_div, le_div_iff₀ (by positivity),mul_comm]
    exact (hbad j).le.trans ((w j).trunc_le hn hv.le _)
  have hr' (j) : (w j).S ⊆ closedBall 0 r :=
    fun _ hy => hr (le_trans ((w j).upper hy) (hu j))
  have hηa (j) : η j ≤ a := min_le_left _ _
  have hi (j) : closedBall x a ⊆ (w j).S :=
    fun _ hy => (w j).lower (le_trans (hball hy) (neg_le_neg (hηa j)))
  have hp (j) : (Model.perimeter (w j).E).toReal ≤
      v + perimeterFactor a M c * (v + v) := by
    have hd : (w j).d ≤ v := by
      linarith only [(hbad j).le.trans ((w j).trunc_le hn hv.le _),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ((w j).nonnegative hn)]
    exact ((w j).perimeter_bound hn hv.le hc ha (hi j)).trans
      (add_le_add hd (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (abs_nonneg _)))
  let P := fun j => slope (envelope (w j).S) (w j).u 0
  choose T hT using fun j => (w j).transport hn hc
  have hH := hausdorff_of_signed_collars hn hk ht (fun j => (hη j).le)
    (S := fun j => (w j).S) (fun j => (w j).lower) (fun j => (w j).upper)
  obtain ⟨k,t,hk',_,_,_,hcore⟩ := original_stationary_core
    (S := fun j => (w j).S) (E := fun j => (w j).E)
    (f := fun j => (w j).f) (b₀ := fun j => (w j).b)
    (u := fun j => (w j).u) (L := fun j => (w j).L)
    (φ := fun j => (w j).φ) (T := T) (H := fun j => (w j).H) (U := fun j => (w j).U)
    (M := M) (P := P) (d := fun j => (w j).d)
    hn hk hN hvK (fun j => (w j).stationary) (fun j => (w j).convex)
    (fun j => (w j).bound) hH (fun j => (w j).supports)
    (fun j => (w j).lip) (fun _ => rfl) hT (fun j => (w j).target) hp
    (fun j => (w j).deficit hn) (fun _ => rfl) hlim
  let τ := collarWidth c a (stripBound a M)
  have hC : 0 ≤ stripBound a M := by unfold stripBound;positivity
  have hτ : 0 < τ := collarWidth_pos ha hc hC
  obtain ⟨V,D,hV,hD,hdata⟩ := hcore τ hτ
  let b := (W (1/(2*c)))⁻¹
  let B' := 4 * stripBound a M
  let C := testFactor n r a c M
  have hb : 0 < b := inv_pos.mpr (W_pos _)
  have hB : 0 ≤ B' := by unfold B'; positivity
  have hfreq : ∃ᶠ j in atTop, HasAlignedCollarData (w j).S (w j).forward (w j).d b B' C D := by
    apply hk'.tendsto_atTop.frequently
    apply Eventually.frequently
    filter_upwards [hdata,(ht.comp hk'.tendsto_atTop).eventually (Iic_mem_nhds hτ)]
      with j hj hkj
    exact (w (k j)).collar_for_core hn hk hc ha (hi _) (hr' _) (hT _) hkj hτ
      le_rfl hV hj
  obtain ⟨j₀,hj₀⟩ := exists_nat_gt (collarTruncBound b B' C D)
  obtain ⟨j,hj,hlarge⟩ := (hfreq.and_eventually (eventually_ge_atTop j₀)).exists
  change HasAlignedCollarData (w j).S (w j).forward (w j).d b B' C D at hj
  obtain ⟨t,y,X,E,V,S,d,hV,hp',hi',hc',hd,hbd,hpos,htest,hmi,hmean⟩ := hj
  have hy : AEMeasurable (fun x => (w j).forward x + t) (volume.restrict (w j).S) :=
    ((w j).measurable hn).add aemeasurable_const
  obtain ⟨z,_,hz⟩ := collar_trunc_minimum (w j).stationary.1.1.measure_ne_top hV hy
    hp' hi' hc' hb hB ((w j).nonnegative hn) hd hbd hpos htest hmi hmean (-t)
  simp only [add_neg_cancel_right] at hz
  have hL : collarTruncBound b B' C D ≤ (j:ℝ)+1 := by
    have hj' : (j₀:ℝ) ≤ j := by exact_mod_cast hlarge
    linarith
  exact (hbad j).not_ge ((hmin j z).trans
    (hz.trans (mul_le_mul_of_nonneg_right hL ((w j).nonnegative hn))))

end OriginalNearby
end Crossing.Contact
end
