module

public import Frontier.GraphJetPair

@[expose] public section
open Set Metric
open scoped ContDiff NNReal
noncomputable section
namespace Crossing.Contact

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D : Set X} {V : X → Y} {F : Y → Z} {M L K : ℝ}

private theorem jet_comp_sub {a b : Y →L[ℝ] Z} {u v : X →L[ℝ] Y} {s : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (ha : ‖a‖ ≤ L) (hv : ‖v‖ ≤ M)
    (hab : ‖a - b‖ ≤ K * (M * (3*s))) (huv : ‖u-v‖ ≤ M*s) :
    ‖a.comp u - b.comp v‖ ≤ (L*M + 3*K*M^2)*s := by
  rw [show a.comp u - b.comp v = a.comp (u-v) + (a-b).comp v by
    ext x; simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add
    ((a.opNorm_comp_le _).trans (mul_le_mul ha huv (norm_nonneg _) hL))
    (((a-b).opNorm_comp_le _).trans (mul_le_mul hab hv (norm_nonneg _) (by positivity)))).trans_eq
      (by ring))

theorem GraphJet.post (hv : GraphJet V D M) (hc : Convex ℝ D)
    (hf : Differentiable ℝ F) (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hb : ∀ x ∈ D, ‖fderiv ℝ F (V x)‖ ≤ L)
    (hl : ∀ x ∈ D, ∀ y ∈ D,
      ‖fderiv ℝ F (V y)-fderiv ℝ F (V x)‖ ≤ K * ‖V y-V x‖) :
    GraphJet (F ∘ V) D (L*M+3*K*M^2) := by
  have hc' (x) (hx : x ∈ D) (y) (hy : y ∈ D) (s) (hs : 0 ≤ s) (h : ‖y-x‖ ≤ 3*s)
      (h' : ‖fderiv ℝ V y-fderiv ℝ V x‖ ≤ M*s) :
      ‖fderiv ℝ (F ∘ V) y-fderiv ℝ (F ∘ V) x‖ ≤ (L*M+3*K*M^2)*s := by
    rw [fderiv_comp y (hf _) (hv.diff _ hy),fderiv_comp x (hf _) (hv.diff _ hx)]
    apply jet_comp_sub hM hL hK hs (hb _ hy) (hv.bound _ hx) _ h'
    exact (hl x hx y hy).trans (mul_le_mul_of_nonneg_left
      ((hc.norm_image_sub_le_of_norm_fderiv_le hv.diff hv.bound hx hy).trans
        (mul_le_mul_of_nonneg_left h hM)) hK)
  refine ⟨fun x hx => (hf _).comp x (hv.diff _ hx),?_,?_,?_⟩
  · intro x hx
    rw [fderiv_comp _ (hf _) (hv.diff _ hx)]
    exact ((fderiv ℝ F (V x)).opNorm_comp_le _).trans
      ((mul_le_mul (hb x hx) (hv.bound x hx) (norm_nonneg _) hL).trans
        (le_add_of_nonneg_right (by positivity)))
  · intro x hx y hy t ht ht1 hxy
    have hh : t^8 ≤ t^7 := pow_le_pow_of_le_one ht.le ht1 (by decide)
    apply hc' _ hx _ hy _ (by positivity) _ (hv.mod8 _ hx _ hy t ht ht1 hxy)
    linarith only [hxy,hh,show 0 ≤ t^7 by positivity]
  intro x hx y hy t ht ht1 hxy
  have hh : t^4 ≤ t^3 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  apply hc' _ hx _ hy _ (by positivity) _ (hv.mod4 _ hx _ hy t ht ht1 hxy)
  linarith only [hxy,hh]

theorem InteriorJet.post [FiniteDimensional ℝ X] {r : ℝ} (hv : InteriorJet V r)
    (hf : ContDiff ℝ ∞ F) : InteriorJet (F ∘ V) r := by
  refine ⟨(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contDiffOn hv.1,?_⟩
  intro s hs
  obtain ⟨M,hM,hm⟩ := hv.2 _ hs
  have hc : IsCompact (V '' closedBall 0 s) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hv.1.continuousOn.mono (closedBall_subset_ball hs))
  have hsub (x) (hx : x ∈ ball (0:X) s) :
      V x ∈ V '' closedBall 0 s := ⟨x,ball_subset_closedBall hx,rfl⟩
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by simp)
  obtain ⟨L,hl⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hloc : LocallyLipschitzOn (V '' closedBall 0 s) (fderiv ℝ F) := by
    intro y _
    obtain ⟨K,B,hB,hk⟩ := hd.locallyLipschitz y
    exact ⟨K,B,mem_nhdsWithin_of_mem_nhds hB,hk⟩
  obtain ⟨K,hk⟩ := hloc.exists_lipschitzOnWith_of_compact hc
  let J := max L 0
  have hJ : 0 ≤ J := le_max_right _ _
  refine ⟨J*M + 3 * (K:ℝ) * M^2,by positivity,?_⟩
  apply hm.post (convex_ball _ _) (hf.differentiable (by simp)) hM hJ (NNReal.coe_nonneg K)
  · exact fun x hx => (hl _ (hsub x hx)).trans (le_max_left _ _)
  intro x hx y hy
  rw [← dist_eq_norm,← dist_eq_norm]
  exact hk.dist_le_mul _ (hsub y hy) _ (hsub x hx)

end Crossing.Contact
end
