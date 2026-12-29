module

public import Frontier.RankBarrier
public import Frontier.RankTrace

@[expose] public section

/-! Integrate the pointwise barrier inequality, keeping all radius and
dimension factors explicit. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {V : T → ℝ} {F : T → T} {A : T → T →L[ℝ] T} {x : T}
  {φ q : ℝ → ℝ} {R ε l B L M : ℝ}


structure RankData (A : T → T →L[ℝ] T) (V : T → ℝ) (F : T → T) (M B L : ℝ) (x : T) :
    Prop where
  diffV : DifferentiableAt ℝ V x
  diffF : DifferentiableAt ℝ F x
  diffA : DifferentiableAt ℝ A x
  symm : ∀ v w, inner ℝ (A x v) w = inner ℝ v (A x w)
  upper : ∀ w, inner ℝ (A x w) w ≤ ‖w‖^2
  lip : ‖fderiv ℝ A x‖ ≤ M
  center : ‖A x - ContinuousLinearMap.id ℝ T‖ ≤ M * ‖x‖
  lower : (1:ℝ)/8 * ‖x‖^2 ≤ inner ℝ (A x x) x
  nonneg : 0 ≤ V x
  div : traceDiv F x ≤ L * V x
  drift : ‖F x - A x (gradient V x)‖ ≤ B * V x

variable [MeasurableSpace T] [BorelSpace T]

theorem rank_integrated_barrier
    (hd : 1 ≤ Module.finrank ℝ T)
    (hK : RankKernel (Module.finrank ℝ T) R ε φ q)
    (hε : 0 < ε) (hε' : ε < R) (hR : R ≤ 1)
    (hsmall : R*(2*(Module.finrank ℝ T:ℝ)*M+B+L) ≤ 1/16)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hi : IntegrableOn V (ball 0 R))
    (hY : LocallyLipschitz (rankFlux A V F φ q))
    (ha : ∀ᵐ x ∂volume.restrict (ball 0 R), RankData A V F M B L x) :
    (∫ x in ball 0 R, V x) ≤
      rankMeanCost (Module.finrank ℝ T) M B L * (1/ε^(Module.finrank ℝ T)) *
        (∫ x in ball 0 ε, V x) := by
  let _ : Nontrivial T := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  let Y := rankFlux A V F φ q
  let C := rankMeanCost (Module.finrank ℝ T) M B L * (1/ε^(Module.finrank ℝ T))
  have hy : ∀ x, R ≤ ‖x‖ → Y x = 0 := by
    intro x hx
    obtain ⟨hp,hq⟩ := hK.zero _ hx
    simp [Y,rankFlux,hp,hq]
  have hI : IntegrableOn (traceDiv Y) (ball 0 R) :=
    (rank_trace_integral (μ := volume) hY hy).1.integrableOn
  have he := rank_trace_ball (μ := volume) hY hy (hε.trans hε')
  have hn (t : ℝ) : ∀ᵐ x ∂(volume : Measure T), x ∉ sphere 0 t := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using addHaar_sphere volume (0:T) t
  have h₁ : IntegrableOn (fun x => 16 * traceDiv Y x + V x) (ball 0 R) :=
    (hI.const_mul 16).add hi
  have h₂ : IntegrableOn (fun x => C * (ball 0 ε).indicator V x) (ball 0 R) :=
    (hi.indicator measurableSet_ball).const_mul C
  have hle : (∫ x in ball 0 R, 16 * traceDiv Y x + V x) ≤
      ∫ x in ball 0 R, C * (ball 0 ε).indicator V x := by
    apply integral_mono_ae h₁ h₂
    filter_upwards [ae_restrict_mem measurableSet_ball,ha,ae_restrict_of_ae (hn 0),
      ae_restrict_of_ae (hn ε)] with x hx hw hx0 hxε
    rw [mem_ball,dist_zero_right] at hx
    simp only [mem_sphere,dist_zero_right] at hx0 hxε
    exact rankFlux_barrier hK hε hε' hR hsmall hL hB hM
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)) hx hxε
      hw.diffV hw.diffF hw.diffA hw.symm hw.upper hw.lip hw.center hw.lower hw.nonneg hw.div hw.drift
  rw [integral_add (hI.const_mul 16) hi,integral_const_mul,he,mul_zero,zero_add,
    integral_const_mul,integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr (ball_subset_ball hε'.le)] at hle
  exact hle

end Crossing.Contact
end
