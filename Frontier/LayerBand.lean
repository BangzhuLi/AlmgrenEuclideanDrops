module

public import Frontier.HullRate

@[expose] public section

/-! A common pair of constant-speed layers and a uniform bound for their
volume gap. Both the moving sublevel and the initial body lie in the band. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

theorem layer_integral_gap {L H : Set (Model.X n)} {C : ℝ}
    (hm : MeasurableSet L) (hHA : A ⊆ H) (hHB : B ⊆ H)
    (hAL : L ⊆ A) (hBL : L ⊆ B) (hH : volume H < ⊤) (hf : IntegrableOn f H volume)
    (hC : 0 ≤ C) (hb : ∀ x ∈ H \ L, ‖f x‖ ≤ C) :
    |(∫ x in A, f x) - ∫ x in B, f x| ≤ 2 * C * (volume.real H - volume.real L) := by
  have ha := layer_integral_abs_sub_le hm hAL hHA hH (hf.mono_set hHA) hC
    (fun x hx => hb x ⟨hHA hx.1,hx.2⟩)
  have hc := layer_integral_abs_sub_le hm hBL hHB hH (hf.mono_set hHB) hC
    (fun x hx => hb x ⟨hHB hx.1,hx.2⟩)
  rw [abs_sub_comm] at hc
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hc).trans_eq (by ring))

theorem signed_layer_band (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : Continuous ψ) (a : ℝ) :
    let D := K + closedBall (0 : Model.X n) 1
    let d := signedSupport K
    let R := layerRegion D d ψ a
    ∃ C J : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ L H : Set (Model.X n), MeasurableSet L ∧ L ⊆ K ∧ K ⊆ H ∧
        L ⊆ R t ∧ R t ⊆ H ∧ H ⊆ D ∧ volume.real H - volume.real L ≤ J*t ∧
        ∀ x ∈ H \ L, |d x| ≤ C*t := by
  intro D d R
  obtain ⟨hD,hsub,_⟩ := layer_ambient hk
  obtain ⟨M,hM⟩ := hD.1.exists_bound_of_continuousOn hψ.continuousOn
  let C := |M| + |a|
  have hC : 0 ≤ C := by unfold C; positivity
  let Z := fun (s : ℝ) => layerRegion D d (fun _ => s) 0
  let I := fun (s : ℝ) => ∫ _ in frontier K, s ∂σ
  have hv (s : ℝ) : Tendsto (fun t => (volume.real (Z s t) - volume.real K)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (I s)) := by
    simpa only [setIntegral_one_eq_measureReal,mul_one] using
      signed_layer_first_variation hn hk hr hs hg (LocallyLipschitz.const s)
        (LocallyLipschitz.const (1:ℝ)) 0
  let J := |I C - I (-C)| + 1
  have hJ : I C - I (-C) < J :=
    (le_abs_self _).trans_lt (lt_add_one _)
  have hp := ((hv C).sub (hv (-C))).eventually (gt_mem_nhds hJ)
  refine ⟨C,J,hC,by unfold J; positivity,?_⟩
  have hm : ∀ s t, MeasurableSet (Z s t) := fun s t =>
    layerRegion_measurable hD.1 (continuous_signedSupport hn hk) continuous_const 0 t
  have ht1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ t : ℝ in 𝓝 0, t < 1).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,ht1,self_mem_nhdsWithin] with t hgap ht ht'
  have ht0 : 0 < t := ht'
  have hct := mul_nonneg hC ht0.le
  have hz (x) (s : ℝ) : x ∈ Z s t ↔ x ∈ D ∧ d x ≤ s*t := by
    change (x ∈ D ∧ d x ≤ t*s + 0*t^2) ↔ _
    rw [zero_mul,add_zero,mul_comm t s]
  have hψ' (x) (hx : x ∈ D) : |t*ψ x + a*t^2| ≤ C*t := by
    have hx' : |ψ x| ≤ |M| := by
      rw [← Real.norm_eq_abs]
      exact (hM x hx).trans (le_abs_self _)
    have hsq : t^2 ≤ t := by nlinarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos ht0,abs_of_nonneg (sq_nonneg t),mul_comm t]
    exact (add_le_add (mul_le_mul_of_nonneg_right hx' ht0.le)
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg a))).trans_eq (add_mul _ _ _).symm
  refine ⟨Z (-C) t,Z C t,hm _ _,?_,?_,?_,?_,inter_subset_left,?_,?_⟩
  · intro x hx
    have he := ((hz x _).mp hx).2
    rw [neg_mul] at he
    exact (signedSupport_nonpos_iff hn hk).mp (he.trans (neg_nonpos.mpr hct))
  · intro x hx
    exact (hz x _).mpr ⟨hsub hx,((signedSupport_nonpos_iff hn hk).mpr hx).trans hct⟩
  · intro x hx
    obtain ⟨hy,hz'⟩ := (hz x _).mp hx
    rw [neg_mul] at hz'
    exact ⟨hy,hz'.trans (abs_le.mp (hψ' x hy)).1⟩
  · rintro x ⟨hx,he⟩
    exact (hz x _).mpr ⟨hx,le_trans he (abs_le.mp (hψ' x hx)).2⟩
  · rw [← sub_div,sub_sub_sub_cancel_right] at hgap
    exact ((div_lt_iff₀ ht0).mp hgap).le
  · rintro x ⟨hx,hx'⟩
    have hhi := (hz x _).mp hx
    have hlo : -(C*t) < d x := by
      rw [← neg_mul]
      exact lt_of_not_ge (fun h => hx' ((hz x _).mpr ⟨hhi.1,h⟩))
    exact abs_le.mpr ⟨hlo.le,hhi.2⟩

end Crossing.Contact
end
