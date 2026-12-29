module

public import Frontier.DisplacementConvolution

@[expose] public section

/-! Paper I §10.1. Compact product tests suffice when the first
marginal has uniformly compact support and masses are bounded. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K F D : Set (Model.X n)} {μ : Measure (Model.X n)}

private theorem compact_source_weights (hd : IsCompact D) {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset (Model.X n)) (w : Model.X n → Model.X n → ℝ),
      (∀ i, Continuous (w i)) ∧ (∀ i, HasCompactSupport (w i)) ∧
      (∀ i x, 0 ≤ w i x) ∧ (∀ i x, w i x ≠ 0 → dist x i < r) ∧
      (∀ x ∈ D, ∑ i ∈ s, w i x = 1) := by
  classical
  have hp := half_pos hr
  obtain ⟨t,_,ht,hc⟩ := hd.elim_finite_subcover_image (b := D)
    (c := fun i => ball i (r/2)) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_ball_self hp⟩)
  let s := ht.toFinset
  let b := fun i x : Model.X n => max (r - dist x i) 0
  let m := fun x => ∑ i ∈ s, b i x
  let w := fun i x => b i x / max (r/2) (m x)
  have hb (i) : Continuous (b i) := by unfold b; fun_prop
  have hm : Continuous m := continuous_finsetSum s fun i _ => hb i
  have hp' (x) : 0 < max (r/2) (m x) := hp.trans_le (le_max_left _ _)
  have h0 (i x) (h : r ≤ dist x i) : w i x = 0 := by
    simp [w,b,max_eq_right (sub_nonpos.mpr h)]
  refine ⟨s,w,fun i => (hb i).div (continuous_const.max hm)
    (fun x => (hp' x).ne'),?_,?_,?_,?_⟩
  · intro i
    apply HasCompactSupport.intro (isCompact_closedBall i r)
    intro x hx
    exact h0 i x (le_of_not_ge (mt mem_closedBall.mpr hx))
  · exact fun i x => div_nonneg (le_max_right _ _) (hp' x).le
  · exact fun i x h => lt_of_not_ge (mt (h0 i x) h)
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hc hx)
    have hi' : i ∈ s := ht.mem_toFinset.mpr hi
    have hm' : r/2 ≤ m x := by
      have hxi' := mem_ball.mp hxi
      refine le_trans (b := b i x) ?_ (Finset.single_le_sum
        (f := fun j => b j x) (fun j _ => le_max_right _ _) hi')
      exact le_trans (show r/2 ≤ r-dist x i by linarith) (le_max_left _ _)
    unfold w
    rw [← Finset.sum_div,max_eq_right hm']
    exact div_self ((hp.trans_le hm').ne')

/-- Uniform approximation by finite sums of separated compact tests.
The displacement variable ranges over the entire space. -/
theorem compact_product_approx (hd : IsCompact D)
    {G : Model.X n × Model.X n → ℝ} (hG : Continuous G) (hs : HasCompactSupport G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Model.X n)) (w g : Model.X n → Model.X n → ℝ),
      (∀ i, Continuous (w i) ∧ HasCompactSupport (w i) ∧
        Continuous (g i) ∧ HasCompactSupport (g i)) ∧
      ∀ x ∈ D, ∀ u, ‖(∑ i ∈ s, w i x * g i u) - G (x,u)‖ ≤ ε := by
  obtain ⟨r,hr,hur⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hG) ε hε
  obtain ⟨s,w,hw,hwc,hw0,hwr,hws⟩ := compact_source_weights hd hr
  refine ⟨s,w,fun i u => G (i,u),?_,?_⟩
  · intro i
    refine ⟨hw i,hwc i,hG.comp (continuous_const.prodMk continuous_id),?_⟩
    apply HasCompactSupport.intro (hs.isCompact.image continuous_snd)
    intro u hu
    have hi : (i,u) ∉ tsupport G := fun h => hu ⟨(i,u),h,rfl⟩
    exact (notMem_tsupport_iff_eventuallyEq.mp hi).eq_of_nhds
  · intro x hx u
    have heq : ∑ i ∈ s, w i x * (G (i,u) - G (x,u)) =
        (∑ i ∈ s, w i x * G (i,u)) - G (x,u) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hws x hx,one_mul]
    rw [← heq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, w i x * ε := by
        refine Finset.sum_le_sum ?_
        intro i _
        by_cases hi : w i x = 0
        · simp [hi]
        have hit : dist (i,u) (x,u) < r := by
          rw [Prod.dist_eq]
          exact max_lt (by rw [dist_comm]; exact hwr i x hi) (by simpa)
        rw [norm_mul, Real.norm_of_nonneg (hw0 i x)]
        exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hur hit).le) (hw0 i x)
      _ = ε := by rw [← Finset.sum_mul,hws x hx,one_mul]

variable {ι : Type*} {l : Filter ι}

private theorem compact_separated_test {f g : Model.X n → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun z : Model.X n × Model.X n => f z.1 * g z.2) := by
  apply HasCompactSupport.intro (hf.isCompact.prod hg.isCompact)
  intro z hz
  by_cases h : z.1 ∈ tsupport f
  · have h' : z.2 ∉ tsupport g := fun hu => hz ⟨h,hu⟩
    simp [(notMem_tsupport_iff_eventuallyEq.mp h').eq_of_nhds]
  · simp [(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds]

/-- Convergence against products of compactly supported continuous
tests implies convergence against every joint compact test. No separate
tightness condition in the second variable is required. -/
theorem joint_vague_of_compact_products
    {π : ι → Measure (Model.X n × Model.X n)} {ρ : Measure (Model.X n × Model.X n)}
    [∀ j, IsFiniteMeasure (π j)] [IsFiniteMeasure ρ]
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j, (π j).real univ ≤ B)
    (hd : IsCompact D) (hπ : ∀ j, ∀ᵐ z ∂π j, z.1 ∈ D) (hρ : ∀ᵐ z ∂ρ, z.1 ∈ D)
    (hj : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ z, f z.1 * g z.2 ∂π j) l (𝓝 (∫ z, f z.1 * g z.2 ∂ρ)))
    (G : Model.X n × Model.X n → ℝ) (hG : Continuous G) (hs : HasCompactSupport G) :
    Tendsto (fun j => ∫ z, G z ∂π j) l (𝓝 (∫ z, G z ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hpos : 0 < 1+B+ρ.real univ := by positivity
  let δ := ε / (1+B+ρ.real univ)
  have hδ : 0 < δ := div_pos hε hpos
  obtain ⟨s,w,g,hfg,he⟩ := compact_product_approx hd hG hs hδ
  let p := fun i (z : Model.X n × Model.X n) => w i z.1 * g i z.2
  let H := fun z => ∑ i ∈ s, p i z
  have hi (ν : Measure (Model.X n × Model.X n)) [IsFiniteMeasure ν] (i) :
      Integrable (p i) ν := by
    obtain ⟨hw,hwc,hg,hgc⟩ := hfg i
    exact ((hw.comp continuous_fst).mul (hg.comp continuous_snd)).integrable_of_hasCompactSupport
      (compact_separated_test hwc hgc)
  have eqi (ν : Measure (Model.X n × Model.X n)) [IsFiniteMeasure ν] :
      ∫ z, H z ∂ν = ∑ i ∈ s, ∫ z, p i z ∂ν := integral_finsetSum s fun i _ => hi ν i
  have hlim : Tendsto (fun j => ∫ z, H z ∂π j) l (𝓝 (∫ z, H z ∂ρ)) := by
    simp_rw [eqi]
    refine tendsto_finsetSum s ?_
    intro i _
    obtain ⟨hw,hwc,hg,hgc⟩ := hfg i
    exact hj _ _ hw hwc hg hgc
  have hest (ν : Measure (Model.X n × Model.X n)) [IsFiniteMeasure ν]
      (hν : ∀ᵐ z ∂ν, z.1 ∈ D) :
      dist (∫ z, H z ∂ν) (∫ z, G z ∂ν) ≤ δ * ν.real univ := by
    have hH : Integrable H ν := integrable_finsetSum s fun i _ => hi ν i
    rw [dist_eq_norm, ← integral_sub hH (hG.integrable_of_hasCompactSupport hs)]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hν] with z hz
    exact he z.1 hz z.2
  filter_upwards [Metric.tendsto_nhds.mp hlim δ hδ] with j hj'
  have h₁ := (hest _ (hπ j)).trans (mul_le_mul_of_nonneg_left (hB j) hδ.le)
  rw [dist_comm] at h₁
  have h₂ := hest _ hρ
  have eδ : δ * (1+B+ρ.real univ) = ε := div_mul_cancel₀ _ hpos.ne'
  exact lt_of_le_of_lt (dist_triangle4 _ (∫ z, H z ∂π j) (∫ z, H z ∂ρ) _)
    (by linarith only [h₁,hj',h₂,eδ])

variable {A E : ι → Set (Model.X n)} {T : ι → Model.X n → Model.X n}

/-- Upgrade compact product tests of the displacement graph to all
compact tests on source × displacement, with unbounded displacements. -/
theorem displacement_joint_of_products [IsFiniteMeasure μ]
    (hk : IsCompact K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hj : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) l
        (𝓝 ((∫ x in K, f x) * ∫ u, g u ∂μ))) :
    ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) l
        (𝓝 (∫ z, G z ∂(volume.restrict K).prod μ)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hfin (j) : IsFiniteMeasure (volume.restrict (A j)) :=
    ⟨by rw [restrict_apply_univ]; exact (measure_mono (ha j)).trans_lt hd.measure_lt_top⟩
  let Y := fun j x => (x,T j x - x)
  have hm (j) : AEMeasurable (Y j) (volume.restrict (A j)) :=
    aemeasurable_id.prodMk ((ht j).sub aemeasurable_id)
  let π := fun j => (volume.restrict (A j)).map (Y j)
  let ρ := (volume.restrict K).prod μ
  have hb (j) : (π j).real univ ≤ volume.real D := by
    unfold π Measure.real
    rw [map_apply_of_aemeasurable (hm j) MeasurableSet.univ,preimage_univ,restrict_apply_univ]
    exact measureReal_mono (μ := volume) (ha j) hd.measure_ne_top
  have hπ (j) : ∀ᵐ z ∂π j, z.1 ∈ D ∪ K := by
    rw [ae_map_iff (hm j) (measurable_fst (hd.union hk).measurableSet)]
    exact ae_mono (restrict_mono ((ha j).trans subset_union_left) le_rfl)
      (ae_restrict_mem (hd.union hk).measurableSet)
  have hρ : ∀ᵐ z ∂ρ, z.1 ∈ D ∪ K := by
    rw [ae_prod_iff_ae_ae (measurable_fst (hd.union hk).measurableSet)]
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact Eventually.of_forall fun _ => Or.inr hx
  have hj' : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ z, f z.1 * g z.2 ∂π j) l (𝓝 (∫ z, f z.1 * g z.2 ∂ρ)) := by
    intro f g hf hfc hg hgc
    have hfg : Continuous (fun z : Model.X n × Model.X n => f z.1 * g z.2) :=
      (hf.comp continuous_fst).mul (hg.comp continuous_snd)
    unfold ρ π
    simp_rw [integral_map (hm _) hfg.aestronglyMeasurable,integral_prod_mul]
    exact hj f g hf hfc hg hgc
  intro G hG hs
  have h := joint_vague_of_compact_products measureReal_nonneg hb (hd.union hk) hπ hρ hj' G hG hs
  unfold π at h
  simp_rw [integral_map (hm _) hG.aestronglyMeasurable] at h
  exact h

/-- The local target density is recovered from separated compact
tests, with no assumption that the displacement law is concentrated. -/
theorem displacement_density_of_products [l.NeBot] [IsFiniteMeasure μ]
    (hk : IsCompact K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (he : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hl : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (E j) F ∩ S)) l (𝓝 0))
    (hj : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) l
        (𝓝 ((∫ x in K, f x) * ∫ u, g u ∂μ))) :
    ∀ᵐ y ∂volume, μ {u | y-u ∈ K} = F.indicator (fun _ => (1:ℝ≥0∞)) y :=
  displacement_density_of_joint hk hd ha ht hp he hf hl
    (displacement_joint_of_products hk hd ha ht hj)

/-- Positive local mass forces a single translation and gives the
compact product limit at its center. -/
theorem displacement_dirac_of_products [l.NeBot] (hm : μ univ ≤ 1)
    (hk : IsCompact K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (he : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hl : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (E j) F ∩ S)) l (𝓝 0))
    (hj : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) l
        (𝓝 ((∫ x in K, f x) * ∫ u, g u ∂μ)))
    (hkpos : 0 < volume.real K) (hfpos : 0 < volume F) :
    ∃ u, μ = Measure.dirac u ∧ F =ᵐ[volume] ((fun x => x+u) '' K) ∧
      ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
        Continuous g → HasCompactSupport g →
        Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) l
          (𝓝 (∫ x in K, f x * g u)) := by
  have : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨u,hu,huF⟩ := displacement_dirac_of_joint hm hk hd ha ht hp he hf hl
    (displacement_joint_of_products hk hd ha ht hj) hkpos hfpos
  refine ⟨u,hu,huF,?_⟩
  intro f g hfc hfs hgc hgs
  have h := hj f g hfc hfs hgc hgs
  rw [hu,integral_dirac] at h
  rw [integral_mul_const]
  exact h


end Crossing.Contact
end
