module

public import Frontier.ChordLevel
public import Frontier.ChordMajorant
public import Frontier.EqualVolume

@[expose] public section

/-! Equal-volume smooth approximation with a common chord constant.
The constants are selected before the target, tolerance or index. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


theorem convex_min_approx_quadratic {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc₀ : 0 < c) (hq₀ : QuadraticSupport K c) :
    ∃ C M : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (S : Set (Model.X n)) (H : Model.X n → ℝ),
        Model.body S ∧ volume S = volume K ∧
        {x | signedSupport K x ≤ -ε} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ ε} ∧
        ContDiff ℝ 2 H ∧ (∀ b : ℝ, Model.stationary (fun x => b - H x) S b) ∧
        (∀ x ∈ frontier S, |H x + g x - surfacePressure K g| ≤ ε) ∧
        QuadraticSupport S C ∧
        ∃ f : Model.X n → ℝ, StationaryGeometry f S 0 ∧ ConvexOn ℝ S f ∧
          ∀ x ∈ S, 0 - f x ≤ M := by
  obtain ⟨r,M,δ,k,hr,hM,hδ,hroll,hk,hsub,hpos,hint,_,hq⟩ :=
    convex_min_smooth_levels hn hv hg hm
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball hn hm.1
  have hp : signedSupport K p ≤ -s := hball (mem_closedBall_self hs.le)
  obtain ⟨T,hT⟩ := hm.1.1.exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  have hD := signed_sublevel_compact hn hm.1 (r/4)
  obtain ⟨N,hN⟩ := hD.isBounded.exists_norm_le
  have hg' : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn hg'.continuousOn
  refine ⟨tubeChordConstant c r |N|,surfacePressure K g + A + 1,
    tubeChordConstant_pos hc₀ hr (abs_nonneg _),?_⟩
  intro ε hε
  let B := 2 + T^2/2
  have hB : 0 < B := by unfold B; positivity
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  obtain ⟨h,hh,hsmall⟩ := exists_between
    (show 0 < min (min δ ((1/4)/(4/r+|N|)))
      (min (min s (min (r/8) e) / B) (e / (M * (B+1)))) by positivity)
  obtain ⟨ht₀,hu⟩ := lt_min_iff.mp hsmall
  obtain ⟨hl,hs₀⟩ := lt_min_iff.mp ht₀
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hu
  rw [lt_div_iff₀ hB,mul_comm h] at hb
  rw [lt_div_iff₀ (by positivity),mul_comm h] at hc
  rw [lt_div_iff₀ (by positivity),mul_comm h] at hs₀
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  obtain ⟨hb₃,hb₄⟩ := lt_min_iff.mp hb₂
  obtain ⟨hf,hess,hd,ht⟩ := hq h hh hl
  have hcv := tubeLevel_convex hn hm.1 hk hsub hpos hint hh
  obtain ⟨t,_,hbody,hvol,hlo,hhi,hsurf⟩ := select_convex_tube
    (p := p) (b := B*h) hn hm.1 hT hh le_rfl (by linarith only [hp,hb₁]) hf.continuous hcv hd
  let S := {x | tubeLevel K k h x ≤ t}
  have hne : ∀ x ∈ frontier S, gradient (tubeLevel K k h) x ≠ 0 := by
    intro x hx
    have hlow := (ht x ((hsurf x hx).trans_lt hb₃)).1
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hlow)
  obtain ⟨H,hH,hval,hgeom⟩ := level_shape_smooth_curvature hbody rfl hf hne hh
    (fun x _ => hess x)
  have herr (x) (hx : x ∈ frontier S) : |H x + g x - surfacePressure K g| ≤ e := by
    rw [hval hx]
    refine (ht x ((hsurf x hx).trans_lt hb₃)).2.trans ?_
    linarith only [hc,mul_le_mul_of_nonneg_left (hsurf x hx) hM.le]
  have hsd : S ⊆ {x | signedSupport K x ≤ r/4} :=
    fun x hx => (show signedSupport K x ≤ B*h from hhi hx).trans (by linarith only [hb₃,hr])
  have hb' : B*h ≤ ε := hb₄.le.trans (min_le_left _ _)
  have hh' : h ≤ r/4 := by
    unfold B at hb₃
    nlinarith only [hb₃,hr,hh,mul_nonneg (sq_nonneg T) hh.le]
  refine ⟨S,H,hbody,hvol,fun x hx => hlo (le_trans hx (neg_le_neg hb')),
    fun x hx => (show signedSupport K x ≤ B*h from hhi hx).trans hb',hH,hgeom,
    fun x hx => (herr x hx).trans (min_le_left _ _),?_,?_⟩
  · refine tubeLevel_quadratic_support hn hm.1 hq₀ hc₀ hr hroll hk hsub hpos hint hh
      (abs_nonneg N) (fun x hx => (hN x (hsd hx)).trans (le_abs_self _)) hs₀.le hh'
      hbody rfl (fun _ hx => hsd hx) ?_ hne
    intro x hx
    linarith only [(abs_le.mp (hsurf x hx)).1,hb₃,hh',hr]
  · refine stationary_geometry_of_residual (hgeom (surfacePressure K g)) herr ?_
      (min_le_right _ _)
    intro x hx
    have ht' := hA x (hsd hx)
    rw [Real.norm_eq_abs] at ht'
    linarith only [(abs_le.mp ht').1]

end Crossing.Contact
end
