module

public import Frontier.ShearCore

@[expose] public section

/-! Paired potential increments without twice differentiability.
The interior cancels exactly. A first-order estimate is only needed
on two shells of equal, first-order volume. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {u v x y : Model.X n} {t a b m : ℝ}
variable {g : Model.X n → ℝ} {V : ℝ}

variable {r R : ℝ} {c : Model.X n}

theorem integral_shell_difference {f : Model.X n → ℝ} {D : Set (Model.X n)}
    (hf : Continuous f) (hk : IsCompact K) (he : IsCompact E) (hd : MeasurableSet D)
    (hv : volume E = volume K) (hs : D ⊆ K ∩ E)
    (hb : ∀ x ∈ K ∪ E, ‖f x‖ ≤ b) :
    (∫ x in K, f x) - (∫ x in E, f x) ≤ 2 * b * volume.real (K \ D) := by
  have hu : D ⊆ K := fun _ h => (hs h).1
  have hw : D ⊆ E := fun _ h => (hs h).2
  have eq : volume.real (E \ D) = volume.real (K \ D) := by
    rw [measureReal_sdiff hw hd he.measure_ne_top,measureReal_sdiff hu hd hk.measure_ne_top,
      Measure.real,Measure.real, hv]
    rfl
  have h₁ := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K \ D)
    (f := f) (lt_of_le_of_lt (measure_mono sdiff_subset) hk.measure_lt_top)
    (fun x hx => hb x (Or.inl hx.1))
  have h₂ := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := E \ D)
    (f := f) (lt_of_le_of_lt (measure_mono sdiff_subset) he.measure_lt_top)
    (fun x hx => hb x (Or.inr hx.1))
  rw [Real.norm_eq_abs, setIntegral_sdiff hd (hf.continuousOn.integrableOn_compact hk) hu] at h₁
  rw [Real.norm_eq_abs, setIntegral_sdiff hd (hf.continuousOn.integrableOn_compact he) hw,eq] at h₂
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem shear_pair_cancel (hk : IsCompact K) (hg : Continuous g)
    (hu : ‖u‖ = 1) (h : inner ℝ u v = 0) (t : ℝ) :
    let A := shearEquiv h t
    let B := shearEquiv h (-t)
    let f := fun x => g (A x) - g x
    (∫ x in A '' K, g x) + (∫ x in B '' K, g x) - 2*(∫ x in K, g x) =
      (∫ x in K, f x) - ∫ x in B '' K, f x := by
  intro A B f
  have h₀ (S : Set (Model.X n)) (hs : IsCompact S) :
      (∫ x in S, f x) = (∫ x in A '' S, g x) - ∫ x in S, g x := by
    rw [(shear_preserving hu h t).setIntegral_image_emb A.toHomeomorph.measurableEmbedding]
    exact integral_sub ((hg.comp A.continuous).continuousOn.integrableOn_compact hs)
      (hg.continuousOn.integrableOn_compact hs)
  have heq : A '' (B '' K) = K := by
    rw [image_image,show (fun x => A (B x)) = id from funext (fun x => A.apply_symm_apply x)]
    exact image_id _
  rw [h₀ K hk, h₀ _ (hk.image B.continuous), heq]
  ring

theorem shear_pair_potential (hk : Model.body K) (hg : ConvexOn ℝ univ g)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ u v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ x in shearEquiv h t '' K, g x) + (∫ x in shearEquiv h (-t) '' K, g x) -
        2*(∫ x in K, g x) ≤ C * t^2 := by
  obtain ⟨p,hp⟩ := hk.2.2
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨R,hR,hsub⟩ := hk.1.isBounded.subset_ball_lt 0 0
  have hK := hsub.trans Metric.ball_subset_closedBall
  have hgc := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  obtain ⟨L,hL⟩ := ((hg.locallyLipschitzOn isOpen_univ).mono
    (subset_univ _)).exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : Model.X n) (2*(2*R)))
  refine ⟨2 * L * (2*R) * n * (R/r) * volume.real K,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hr hR))] with t ht h1 ht'
  change 0 < t at ht
  change t < 1 at h1
  change t < r/R at ht'
  let a := 1 - t*R/r
  have ha : a ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hr).mpr ((lt_div_iff₀ hR).mp ht')), sub_lt_self _ (by positivity)⟩
  have hta : |t| * R ≤ (1-a)*r := by
    unfold a
    rw [abs_of_pos ht,sub_sub_cancel,div_mul_cancel₀ _ hr.ne']
  have hs := shear_core hk hr hb hK hu hv h ha hta
  have hd : MeasurableSet (restoreSet K p a) :=
    ((hk.1.smul a).image (continuous_id.add continuous_const)).measurableSet
  have hub : ∀ x ∈ K ∪ shearEquiv h (-t) '' K,
      ‖g (shearEquiv h t x) - g x‖ ≤ L * (t * (2*R)) := by
    intro x hx
    have htx : |t| ≤ 1 := (abs_of_pos ht).trans_le h1.le
    have hx₂ : x ∈ closedBall (0 : Model.X n) (2*R) := by
      rcases hx with h0 | ⟨y,hy,rfl⟩
      · exact closedBall_subset_closedBall (by linarith : R ≤ 2*R) (hK h0)
      · exact shear_ball hu hv h (by rwa [abs_neg]) (hK hy)
    have hxa := shear_ball hu hv h htx hx₂
    have hxx := closedBall_subset_closedBall (by linarith : 2*R ≤ 2*(2*R)) hx₂
    refine (hL.norm_sub_le hxa hxx).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [mem_closedBall,dist_zero_right] at hx₂
    exact (shear_motion hu hv h t x).trans (by rw [abs_of_pos ht]; gcongr)
  rw [shear_pair_cancel hk.1 hgc hu h t]
  refine (integral_shell_difference ((hgc.comp (shearEquiv h t).continuous).sub hgc)
    hk.1 (shear_body hk h (-t)).1 hd (shear_volume hu h (-t) hk.1) hs hub).trans ?_
  refine (mul_le_mul_of_nonneg_left (shear_shell_le hk hr hb ha) (by positivity)).trans ?_
  unfold a
  exact le_of_eq (by ring)

end Crossing.Contact
end
