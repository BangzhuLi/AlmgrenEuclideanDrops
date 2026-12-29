module

public import Frontier.CollarWeight

@[expose] public section

/-! Paper I §10.1, from the local median bound to the full shift estimate.
All constants in the conclusion are independent of the transport,
the source, the target, and the chosen componentwise median. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E V S : Set (Model.X n)}
  {X Y : Model.X n → Model.X n} {u : Model.X n} {d : Model.X n → ℝ}
  {δ b B C M : ℝ}

/-- The upper bound in the second part of the displacement-test lemma
for a prescribed divergence d. It applies to every smooth scalar with
the indicated range and gradient bound. -/
def WeightedDisplacementTest (K : Set (Model.X n)) (Y : Model.X n → Model.X n)
    (d : Model.X n → ℝ) (δ C : ℝ) : Prop :=
  ∀ a : Model.X n → ℝ, ContDiff ℝ ∞ a → (∀ z, a z ∈ Icc 0 1) →
    (∀ z, ‖gradient a z‖ ≤ 2 * Real.sqrt (a z)) →
    |∫ x in K, a (Y x-x) * d x| ≤ C * (δ + Real.sqrt (δ * ∫ x in K, a (Y x-x)))

private theorem collarWeight_integrable (hk : volume K ≠ ⊤)
    (hy : AEMeasurable Y (volume.restrict K)) (u : Model.X n) :
    IntegrableOn (fun x => collarWeight u (Y x-x)) K volume := by
  refine (integrableOn_const (C := (1:ℝ)) hk).mono'
    ((collarWeight_contDiff u).continuous.measurable.comp_aemeasurable
      (hy.sub aemeasurable_id)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (collarWeight_bounds u _).1.1]
    exact (collarWeight_bounds u _).1.2

/-- Local square integrability is automatic on a bounded interior set
for a measurable inverse paired almost everywhere to a bounded source.
Only the quantitative median estimate remains as an energy input. -/
theorem collar_local_square_integrable (hk : IsCompact K)
    (hv : MeasurableSet V) (hb : Bornology.IsBounded V)
    (hy : AEMeasurable Y (volume.restrict K))
    (hp : (volume.restrict K).map Y = volume.restrict E)
    (hx : Measurable X) (hi : ∀ᵐ x ∂volume.restrict K, X (Y x) = x)
    (u : Model.X n) :
    IntegrableOn (fun y => ‖y - X y - u‖ ^ 2) (V ∩ E) volume := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [restrict_apply_univ]; exact hk.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict E) := by rw [← hp]; infer_instance
  have hXK : ∀ᵐ y ∂volume.restrict E, X y ∈ K := by
    rw [← hp,ae_map_iff hy (hx hk.measurableSet)]
    filter_upwards [hi,ae_restrict_mem hk.measurableSet] with x hxi hxk
    rwa [hxi]
  obtain ⟨R,hR⟩ := hk.isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  unfold IntegrableOn
  rw [← restrict_restrict hv]
  refine (integrable_const ((L+R+‖u‖)^2)).mono' ?_ ?_
  · exact (((measurable_id.sub hx).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hv,ae_restrict_of_ae hXK] with y hyv hyk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h₁ := (norm_sub_le y (X y)).trans (add_le_add (hL y hyv) (hR _ hyk))
    have h₂ := (norm_sub_le (y-X y) u).trans (add_le_add h₁ le_rfl)
    exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2

/-- Reaching the collar: outside S use positivity of d. On S, pull
back the local target energy by Y and the inverse identity. Neither
a global second moment nor measurability of the core is required. -/
theorem collar_weight_from_median
    (hk : volume K ≠ ⊤) (hv : MeasurableSet V)
    (hy : AEMeasurable Y (volume.restrict K))
    (hp : (volume.restrict K).map Y = volume.restrict E)
    (hi : ∀ᵐ x ∂volume.restrict K, X (Y x) = x)
    (hc : ∀ᵐ x ∂volume.restrict K, x ∈ S → Y x ∈ V)
    (hb : 0 < b) (hB : 0 ≤ B)
    (hd : AEStronglyMeasurable d (volume.restrict K))
    (hbd : ∀ᵐ x ∂volume.restrict K, |d x| ≤ B)
    (hpos : ∀ᵐ x ∂volume.restrict K, x ∉ S → b ≤ d x)
    (hmi : IntegrableOn (fun y => ‖y - X y - u‖ ^ 2) (V ∩ E) volume) :
    b * (∫ x in K, collarWeight u (Y x-x)) ≤
      (∫ x in K, collarWeight u (Y x-x) * d x) +
      (b+B) * (∫ y in V ∩ E, ‖y - X y - u‖ ^ 2) := by
  let F := fun y => ‖y - X y - u‖ ^ 2
  let H := V.indicator F
  have ht : Integrable H ((volume.restrict K).map Y) := by
    rw [hp]
    apply (integrable_indicator_iff hv).mpr
    unfold IntegrableOn
    rw [restrict_restrict hv]
    exact hmi
  have ht' : Integrable (fun x => H (Y x)) (volume.restrict K) :=
    (integrable_map_measure ht.1 hy).mp ht
  have he : (∫ x in K, H (Y x)) = ∫ y in V ∩ E, ‖y - X y - u‖ ^ 2 := by
    rw [← integral_map hy ht.1,hp]
    unfold H
    rw [integral_indicator hv,restrict_restrict hv]
  have hw := collarWeight_integrable hk hy u
  have hw' : Integrable (fun x => collarWeight u (Y x-x) * d x) (volume.restrict K) :=
    hw.mul_bdd hd (by simpa only [Real.norm_eq_abs] using hbd)
  rw [← he,← integral_const_mul,← integral_const_mul,← integral_add hw' (ht'.const_mul (b+B))]
  refine integral_mono_ae (hw.const_mul b) (hw'.add (ht'.const_mul (b+B))) ?_
  filter_upwards [hi,hc,hbd,hpos] with x hx hcx hdx hpx
  have hw0 := (collarWeight_bounds u (Y x-x)).1.1
  change b * collarWeight u (Y x-x) ≤ collarWeight u (Y x-x) * d x + (b+B) * H (Y x)
  by_cases hs : x ∈ S
  · have hs' : H (Y x) = ‖Y x-x-u‖ ^ 2 := by
      unfold H F
      rw [indicator_of_mem (hcx hs),hx]
    rw [hs']
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hdx).1 hw0
    have h₂ := mul_le_mul_of_nonneg_left (collarWeight_bounds u (Y x-x)).2.1
      (add_nonneg hb.le hB)
    linarith only [h₁,h₂]
  · have hh : 0 ≤ H (Y x) := indicator_nonneg (fun _ _ => sq_nonneg _) _
    rw [mul_comm b]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hpx hs) hw0)
      (mul_nonneg (add_nonneg hb.le hB) hh)

/-- Uniform coefficient after completing the square in √A. -/
def collarTruncBound (b B C M : ℝ) : ℝ :=
  2 * (2*b*(C + (b+B)*M) + C^2) / b^2

private theorem collar_absorption {A I Q : ℝ}
    (hb : 0 < b) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (h : b*A ≤ I + (b+B)*Q) (hi : |I| ≤ C*(δ + Real.sqrt (δ*A)))
    (hm : Q ≤ M*δ) : 2*A ≤ collarTruncBound b B C M * δ := by
  have h' : b*A ≤ C*(δ + Real.sqrt (δ*A)) + (b+B)*(M*δ) :=
    h.trans (add_le_add ((le_abs_self _).trans hi)
      (mul_le_mul_of_nonneg_left hm (add_nonneg hb.le hB)))
  rw [Real.sqrt_mul hδ] at h'
  have hsq := sq_nonneg (b*Real.sqrt A - C*Real.sqrt δ)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hδ] at hsq
  unfold collarTruncBound
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hb)]
  linarith only [hsq,mul_le_mul_of_nonneg_left h' hb.le]

/-- Linear bound for the full truncated displacement at the median
center. The constants are exactly the collar lower bound, divergence
bound, weighted testing constant, and local median constant. -/
theorem collar_trunc_at_median
    (hk : volume K ≠ ⊤) (hv : MeasurableSet V)
    (hy : AEMeasurable Y (volume.restrict K))
    (hp : (volume.restrict K).map Y = volume.restrict E)
    (hi : ∀ᵐ x ∂volume.restrict K, X (Y x) = x)
    (hc : ∀ᵐ x ∂volume.restrict K, x ∈ S → Y x ∈ V)
    (hb : 0 < b) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hd : AEStronglyMeasurable d (volume.restrict K))
    (hbd : ∀ᵐ x ∂volume.restrict K, |d x| ≤ B)
    (hpos : ∀ᵐ x ∂volume.restrict K, x ∉ S → b ≤ d x)
    (ht : WeightedDisplacementTest K Y d δ C)
    (hmi : IntegrableOn (fun y => ‖y - X y - u‖ ^ 2) (V ∩ E) volume)
    (hm : (∫ y in V ∩ E, ‖y - X y - u‖ ^ 2) ≤ M * δ) :
    (∫ x in K, min 1 (‖Y x-x-u‖ ^ 2)) ≤ collarTruncBound b B C M * δ := by
  have h := collar_weight_from_median hk hv hy hp hi hc hb hB hd hbd hpos hmi
  have hw := ht (collarWeight u) (collarWeight_contDiff u)
    (fun z => (collarWeight_bounds u z).1) (collarWeight_gradient_le u)
  have hA : 0 ≤ ∫ x in K, collarWeight u (Y x-x) :=
    integral_nonneg fun x => (collarWeight_bounds u _).1.1
  refine le_trans ?_ (collar_absorption hb hB hδ hA h hw hm)
  rw [← integral_const_mul]
  exact integral_mono (trunc_displacement_integrable hk hy u)
    ((collarWeight_integrable hk hy u).const_mul 2)
    (fun x => (collarWeight_bounds u (Y x-x)).2.2)

/-- The minimum satisfies the same bound. The conclusion allows an
arbitrary translation of the target, including undoing the preliminary
alignment used to obtain the local median estimate. -/
theorem collar_trunc_minimum
    (hk : volume K ≠ ⊤) (hv : MeasurableSet V)
    (hy : AEMeasurable Y (volume.restrict K))
    (hp : (volume.restrict K).map Y = volume.restrict E)
    (hi : ∀ᵐ x ∂volume.restrict K, X (Y x) = x)
    (hc : ∀ᵐ x ∂volume.restrict K, x ∈ S → Y x ∈ V)
    (hb : 0 < b) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hd : AEStronglyMeasurable d (volume.restrict K))
    (hbd : ∀ᵐ x ∂volume.restrict K, |d x| ≤ B)
    (hpos : ∀ᵐ x ∂volume.restrict K, x ∉ S → b ≤ d x)
    (ht : WeightedDisplacementTest K Y d δ C)
    (hmi : IntegrableOn (fun y => ‖y - X y - u‖ ^ 2) (V ∩ E) volume)
    (hm : (∫ y in V ∩ E, ‖y - X y - u‖ ^ 2) ≤ M * δ) (t : Model.X n) :
    ∃ v : Model.X n,
      (∀ w : Model.X n, (∫ x in K, min 1 (‖Y x+t-x-v‖ ^ 2)) ≤
        ∫ x in K, min 1 (‖Y x+t-x-w‖ ^ 2)) ∧
      (∫ x in K, min 1 (‖Y x+t-x-v‖ ^ 2)) ≤ collarTruncBound b B C M * δ := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [restrict_apply_univ]; exact hk.lt_top⟩
  have hf : AEStronglyMeasurable (fun x => Y x+t-x) (volume.restrict K) :=
    ((hy.add aemeasurable_const).sub aemeasurable_id).aestronglyMeasurable
  obtain ⟨v,hv'⟩ := exists_truncated_shift hf
  refine ⟨v,hv',(hv' (u+t)).trans ?_⟩
  have he (x) : Y x+t-x-(u+t) = Y x-x-u := by abel
  simp_rw [he]
  exact collar_trunc_at_median hk hv hy hp hi hc hb hB hδ hd hbd hpos ht hmi hm


end Crossing.Contact
end
