module

public import Frontier.GraphPDE
public import Frontier.GraphJet
public import Frontier.PowerIteration
public import Frontier.PowerHolder

@[expose] public section

/-! A local C¹ symmetric solution of a graph equation with C¹ data
has the jet bounds needed by the difference-quotient argument. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s r : ℝ} {U : X → Y} {A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)} {V : X → X} {f : X → ℝ}

private theorem graph_c1_lipschitz (hu : ContDiffOn ℝ 1 U (ball 0 r))
    (hs : s < r) : ∃ L, LipschitzOnWith L U (ball 0 s) := by
  have hi : closedBall (0:X) s ⊆ ball (0:X) r := closedBall_subset_ball hs
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:X) s).exists_bound_of_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hi)
  refine ⟨Real.toNNReal L,(convex_ball 0 s).lipschitzOnWith_of_nnnorm_fderiv_le
    (𝕜 := ℝ) ?_ ?_⟩
  · exact fun x hx => (hu.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hi (ball_subset_closedBall hx)))
  intro x hx
  rw [← NNReal.coe_le_coe,coe_nnnorm]
  exact (hL x (ball_subset_closedBall hx)).trans (Real.le_coe_toNNReal _)

omit [FiniteDimensional ℝ X] in
theorem graph_jet_of_holder {D : Set X} {L M : ℝ}
    (hd : ∀ x ∈ D, DifferentiableAt ℝ U x) (hL : 0 ≤ L)
    (hD : ∀ x ∈ D, ‖fderiv ℝ U x‖ ≤ L) (hM : 0 ≤ M)
    (he : ∀ x ∈ D, ∀ y ∈ D,
      ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ M * ‖x-y‖ ^ ((7:ℝ)/8)) :
    ∃ B : ℝ, 0 ≤ B ∧ GraphJet U D B := by
  let B := L + 3*M
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,hd,fun x hx => (hD x hx).trans (by unfold B; linarith),?_,?_⟩
  · intro x hx y hy t ht _ hxy
    have hpow : (t^8)^((7:ℝ)/8) = t^7 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,← Real.rpow_natCast t 7]
      norm_num
    apply (he y hy x hx).trans
    exact mul_le_mul (by unfold B; linarith)
      ((Real.rpow_le_rpow (norm_nonneg _) hxy (by norm_num : (0:ℝ) ≤ 7/8)).trans_eq hpow)
      (by positivity) hB
  · intro x hx y hy t ht ht₁ hxy
    have hpow : (t^4)^((7:ℝ)/8) ≤ t^3 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht.le,← Real.rpow_natCast t 3]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
    have h₃ : (3:ℝ)^((7:ℝ)/8) ≤ 3 := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
        (by norm_num : (7:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one _)
    refine (he y hy x hx).trans ?_
    calc
      _ ≤ M * ((3*t^4)^((7:ℝ)/8)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hxy (by norm_num)) hM
      _ ≤ M * (3*t^3) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ hpow (by positivity) (by norm_num)) hM
      _ ≤ _ := by unfold B; linarith only [mul_nonneg hL (by positivity : 0 ≤ t^3)]

theorem graph_pde_jet (hp : GraphPDE A V f (ball 0 r))
    (ha : ContDiffOn ℝ 1 A (ball 0 r)) (hv : ContDiffOn ℝ 1 V (ball 0 r))
    (hf : ContDiffOn ℝ 1 f (ball 0 r)) (hs : s < r) :
    ∃ M : ℝ, 0 ≤ M ∧ GraphJet V (ball 0 s) M := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨d,hsd,hdr⟩ := exists_between hs
  let D := ball (0 : X) d
  have hi : D ⊆ ball (0 : X) r := ball_subset_ball hdr.le
  have hj : ball (0:X) s ⊆ D := ball_subset_ball hsd.le
  obtain ⟨P,hP⟩ := graph_c1_lipschitz ha hdr
  obtain ⟨L,hL⟩ := graph_c1_lipschitz hv hdr
  obtain ⟨Q,hQ⟩ := graph_c1_lipschitz hf hdr
  have hd (z) (hz : z ∈ D) : DifferentiableAt ℝ V z :=
    (hv.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hi hz))
  have hn (z) (hz : z ∈ D) : ‖fderiv ℝ V z‖ ≤ (L:ℝ) :=
    norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) hL
  let B := (P:ℝ)*(L:ℝ)+(Q:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  let μ := (Measure.addHaar : Measure X)
  obtain ⟨b,hb⟩ := exists_radial_unit μ
  have hpow : ∀ k, PowerOscillation V (ball 0 s) k := by
    intro k
    refine power_oscillation_of_frozen_mean hL hd hb (by positivity : 0 ≤ 2*B) ?_ k hsd
    intro x hx
    obtain ⟨R,hR⟩ := hp.frames _ (hi hx)
    refine ⟨R,hR.det,hR.bound,hR.elliptic,?_⟩
    intro y t ht hit
    have hstep : ‖R‖ * t ≤ t := mul_le_of_le_one_left ht.le hR.bound
    have hit' := (closedBall_subset_closedBall hstep).trans hit
    have he : ∀ᵐ z ∂μ.restrict D, (fderiv ℝ V z).toLinearMap.IsSymmetric ∧
        |traceDiv ((R.comp R) ∘ V) z - f x| ≤ B * ‖z-x‖ := by
      filter_upwards [ae_restrict_mem (show MeasurableSet D from measurableSet_ball)] with z hz
      refine ⟨hp.symm _ (hi hz),?_⟩
      rw [traceDiv,fderiv_comp z (R.comp R).differentiableAt (hd z hz),(R.comp R).fderiv,hR.tr]
      have h₁ := lipschitzOnWith_iff_norm_sub_le.mp hP hx hz
      have h₂ := lipschitzOnWith_iff_norm_sub_le.mp hQ hz hx
      rw [norm_sub_rev x z] at h₁
      rw [Real.norm_eq_abs] at h₂
      have hall : |(A x - A z) (fderiv ℝ V z)| ≤ (P:ℝ)*‖z-x‖*(L:ℝ) := by
        rw [← Real.norm_eq_abs]
        exact ((A x - A z).le_opNorm _).trans
          (mul_le_mul h₁ (hn z hz) (norm_nonneg _) (by positivity))
      rw [show A x (fderiv ℝ V z) - f x =
        (A x - A z) (fderiv ℝ V z) + (f z - f x) by
          change _ = A x _ - A z _ + _
          rw [hp.equation z (hi hz)]
          ring]
      refine (abs_add_le _ _).trans ((add_le_add hall h₂).trans_eq ?_)
      unfold B
      ring
    refine (frozen_mean_error_bound hL isOpen_ball hb hR.symm hR.det rfl hB
      (by norm_num : (0:ℝ) ≤ 2) hR.elliptic ht hit' he).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hstep _) (by positivity)) ht.le
  obtain ⟨M,hM,hM'⟩ := holder_of_power_oscillations (V := V) (L := (L:ℝ))
    (fun z hz => hn z (hj hz)) hpow (by norm_num : (0:ℝ) < 7/8) (by norm_num)
  exact graph_jet_of_holder (fun z hz => hd z (hj hz)) L.coe_nonneg
    (fun z hz => hn z (hj hz)) hM hM'

end Crossing.Contact
end
