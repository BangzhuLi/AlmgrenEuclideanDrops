import Frontier.WeakChart
import Frontier.NormalLip
import Frontier.ContactUpper

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
    {L₀ : ℝ≥0} {r δ L M : ℝ} {x y z : Model.X n}

private theorem lower_chart_of_bound {G : Module.End ℝ (Model.X n)}
    (hM : 0 < M) (hG : IsUnit G) (hs : G.IsSymmetric)
    (hpos : ∀ v, 0 ≤ inner ℝ (G v) v)
    (hb : ∀ v, inner ℝ (G v) v ≤ M * ‖v‖^2) (v : Model.X n) :
    M⁻¹ * inner ℝ (fderiv ℝ normal z v) v ≤ inner ℝ (Ring.inverse G v) v := by
  let q := Ring.inverse G v
  have hq : G q = v := by
    unfold q
    rw [← Module.End.mul_apply,Ring.mul_inverse_cancel G hG]
    rfl
  have hvr : inner ℝ (G v) q = ‖v‖^2 := by rw [hs v q,hq,real_inner_self_eq_norm_sq]
  have he := hpos (M • q - v)
  rw [map_sub, map_smul,hq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hvr,real_inner_comm q v] at he
  have hn : ‖fderiv ℝ normal z‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ (normal_nonexpansive _)
  have hv : inner ℝ (fderiv ℝ normal z v) v ≤ ‖v‖^2 := by
    apply (real_inner_le_norm _ _).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ normal z).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) hn)) (norm_nonneg _)
  apply (inv_mul_le_iff₀ hM).mpr
  apply hv.trans
  apply (mul_le_mul_iff_right₀ hM).mp
  change M * ‖v‖ ^ 2 ≤ M * (M * inner ℝ q v)
  linarith only [he,hb v]

/-- The geometric coefficient is uniform in the positive regularization
scale. It uses only a chord of K and the Lipschitz constant of u. -/
theorem lowerChartOn_of_chord (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) (L : ℝ) :
    LowerChartOn K (slope (envelope K) u δ) L
      (((1 + L^2 + (L₀:ℝ)) * W L) / (dist x y/2))⁻¹ := by
  let p := slope (envelope K) u δ
  let s := height (envelope K) δ
  let c := dist x y/2
  let N := 1 + L^2 + (L₀:ℝ)
  have hc : 0 < c := half_pos (dist_pos.mpr hne)
  have hN : 0 < N := by unfold N; positivity
  have hW := W_pos L
  have hfr : ∀ᵐ z ∂(volume : Measure (Model.X n)), z ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  filter_upwards [ae_restrict_mem hk.1.measurableSet, ae_restrict_of_ae hfr,
    hl.ae_differentiableWithinAt (μ := volume) hk.1.measurableSet] with z hz hzf hdu
  intro hL
  have hi : z ∈ interior K := by
    by_contra h
    exact hzf ⟨subset_closure hz,h⟩
  have hn := mem_interior_iff_mem_nhds.mp hi
  have hdu' := hdu.differentiableAt hn
  have hp : DifferentiableAt ℝ p z := envelope_slope_differentiable hk hu hl hδ hi hdu'
  have hs : 0 < s z := envelope_height_positive hk hδ hz
  have hm := envelope_le hk.1
  obtain ⟨hsq,_,hsp,_⟩ := coordinate_bounds hk.1 hδ hm hu hl
  let R := radius (envelope K) u z
  have hR : c ≤ R := chord_bound hm (hu z hz) hz hx hy
  have hR' : 0 < R := hc.trans_le hR
  have hsum : (s z)^2 + ‖z + u z‖^2 = R^2 + δ^2 := by
    dsimp only [s,R]
    rw [hsq z hz,radius_sq (u := u) (hm z hz)]
    ring
  have hsc : c ≤ s z * W L := by
    have hh : (s z * W (p z))^2 = R^2 + δ^2 := (scale_normal hs hR' hsum (hsp z hz)).1
    have hwp : W (p z) ≤ W L := by
      have hL' : ‖p z‖ ≤ L := hL
      rw [W,W,Real.norm_of_nonneg ((norm_nonneg _).trans hL')]
      gcongr
    refine hR.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hwp hs.le))
    nlinarith only [hh,sq_nonneg δ,hR',mul_pos hs (W_pos (p z))]
  have hg (w : Model.X n) (hw : w ∈ interior K) := envelope_slope_gradient hk hu hl hδ hw
  have hsg : (fderiv ℝ p z).toLinearMap.IsSymmetric :=
    symmetric_support_derivative hk.2.1 hk.2.2 hg hz hp.hasFDerivAt.hasFDerivWithinAt
  have hun := (envelope_slope_inverse_bound hk hr hu hδ hδ' hi hp).1
  refine lower_chart_of_bound (show 0 < N * W L / c by positivity) hun hsg
    (fun v => (envelope_slope_deriv_lower hk hr hu hδ hδ' hi hp v).trans' (by positivity)) ?_
  intro v
  let G := fderiv ℝ p z
  have huv : inner ℝ (fderiv ℝ u z v) v ≤ (L₀:ℝ) * ‖v‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ u z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ hn hl)
        (norm_nonneg _))) (norm_nonneg _)
  have hpv : inner ℝ (p z) v ^ 2 ≤ L^2 * ‖v‖^2 := by
    rw [← mul_pow]
    have hL' : ‖p z‖ ≤ L := hL
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hL' (norm_nonneg _)).trans (le_abs_self _)))
  have hd : s z • G v = (v + inner ℝ (p z) v • p z) + fderiv ℝ u z v :=
    derivative_slope (Filter.eventually_of_mem hn (fun {y} hy => hsp y hy)) (hg z hi) hp hdu' v
  have hgv : s z * inner ℝ (G v) v ≤ N * ‖v‖^2 := by
    rw [← real_inner_smul_left,hd,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_smul_left]
    unfold N
    linarith only [huv,hpv]
  change inner ℝ (G v) v ≤ N * W L / c * ‖v‖^2
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  have hpv' : 0 ≤ inner ℝ (G v) v := (envelope_slope_deriv_lower hk hr hu hδ hδ' hi hp v).trans' (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hsc hpv',mul_le_mul_of_nonneg_left hgv hW.le]


end Crossing.Contact
end
