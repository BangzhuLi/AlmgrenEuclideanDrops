import LiMath.Measure.FibreScale
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Conditional point masses and uniqueness of a self-coupling.
Resample a second point through the conditional law of the first given its label.
This avoids choosing a measurable point representing each Dirac mass. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace LiMath.Measure.Fibres

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
  [MeasurableEq Y] {μ : Measure X} [IsFiniteMeasure μ] {p : X → Y}

omit [MeasurableEq X] [MeasurableEq Y] in
/-- The resampling plan has the original source as both marginals. -/
theorem resample_marginals (hp : Measurable p) (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : κ ∘ₘ μ.map p = μ) :
    let π := μ ⊗ₘ κ.comap p hp
    π.map Prod.fst = μ ∧ π.map Prod.snd = μ := by
  intro π
  refine ⟨Measure.fst_compProd μ (κ.comap p hp), ?_⟩
  change (μ ⊗ₘ κ.comap p hp).snd = μ
  rw [Measure.snd_compProd]
  refine Eq.trans ?_ hκ
  ext s hs
  rw [Measure.bind_apply hs (κ.comap p hp).aemeasurable,
      Measure.bind_apply hs κ.aemeasurable, lintegral_map (κ.measurable_coe hs) hp]
  rfl

/-- If a draw and its conditional resampling agree, any self-coupling on
matching labels agrees with the diagonal. Conversely, test the resampling itself. -/
theorem unique_on_fibres_iff_resample (hp : Measurable p) (κ : Kernel Y X)
    [IsMarkovKernel κ] (hκ : κ ∘ₘ μ.map p = μ)
    (hs : ∀ᵐ y ∂μ.map p, ∀ᵐ x ∂κ y, y = p x) :
    UniqueOnFibres μ p ↔ ∀ᵐ x ∂μ, ∀ᵐ z ∂κ (p x), x = z := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := resample_marginals hp κ hκ
    have hm : ∀ᵐ q ∂(μ ⊗ₘ κ.comap p hp), p q.1 = p q.2 := by
      apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hp.comp measurable_fst)
        (hp.comp measurable_snd))
      simp only [Kernel.comap_apply]
      exact ae_of_ae_map hp.aemeasurable hs
    have hd : ∀ᵐ q ∂(μ ⊗ₘ κ.comap p hp), q.1 = q.2 := by
      rw [h _ hx hy hm]
      apply (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun measurable_fst measurable_snd)).2
      exact Filter.Eventually.of_forall fun _ => rfl
    have hdraw := Measure.ae_ae_of_ae_compProd
      (κ := κ.comap p hp) (μ := μ) (p := fun q : X × X => q.1 = q.2) hd
    simpa only [Kernel.comap_apply] using hdraw
  · intro h π h₁ h₂ hf
    have ha := ae_of_ae_map (μ := π) measurable_fst.aemeasurable
      (p := fun x => ∀ᵐ z ∂κ (p x), x = z) (by rw [h₁]; exact h)
    have hb := ae_of_ae_map (μ := π) measurable_snd.aemeasurable
      (p := fun x => ∀ᵐ z ∂κ (p x), x = z) (by rw [h₂]; exact h)
    have diag : (id : X × X → X × X) =ᵐ[π] (fun q => (q.1,q.1)) := by
      filter_upwards [hf, ha, hb] with q hq hq₁ hq₂
      change ∀ᵐ z ∂κ (p q.1), q.1 = z at hq₁
      rw [hq] at hq₁
      obtain ⟨z,h₁z,h₂z⟩ := (hq₁.and hq₂).exists
      exact Prod.ext rfl (h₂z.trans h₁z.symm)
    calc
      π = π.map id := Measure.map_id.symm
      _ = π.map ((fun x : X => (x,x)) ∘ Prod.fst) := Measure.map_congr diag
      _ = μ.map (fun x => (x,x)) := by
        have hm : Measurable (fun x : X => (x,x)) := measurable_id.prodMk measurable_id
        rw [← Measure.map_map hm measurable_fst, h₁]

omit [MeasurableEq Y] [IsFiniteMeasure μ] in
/-- A conditional law supported on its own fibre is a point mass exactly
when the conditional resampling returns the starting point almost surely. -/
theorem resample_iff_dirac (hp : Measurable p) (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : κ ∘ₘ μ.map p = μ) (hs : ∀ᵐ y ∂μ.map p, ∀ᵐ x ∂κ y, y = p x) :
    (∀ᵐ x ∂μ, ∀ᵐ z ∂κ (p x), x = z) ↔ ∀ᵐ y ∂μ.map p, ∃ x, κ y = Measure.dirac x := by
  have hA : MeasurableSet {x | ∀ᵐ z ∂κ (p x), x = z} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := κ.comap p hp)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl) measurable_const
  have hiff := Measure.ae_comp_iff (μ := μ.map p) (κ := κ)
    (p := fun x => ∀ᵐ z ∂κ (p x), x = z) hA
  rw [hκ] at hiff
  rw [hiff]
  constructor
  · intro h
    filter_upwards [h,hs] with y hy hsy
    obtain ⟨x,hx,hxy⟩ := (hy.and hsy).exists
    rw [← hxy] at hx
    have he : (κ y).map (fun _ => x) = (κ y).map id := Measure.map_congr (show (fun _ : X => x) =ᵐ[κ y] id from hx)
    refine ⟨x,?_⟩
    simpa using he.symm
  · intro h
    filter_upwards [h,hs] with y hy hsy
    obtain ⟨x,hx⟩ := hy
    have hat : ∀ᵐ w ∂κ y, w = x := by rw [hx]; simp
    filter_upwards [hsy,hat] with w hwy hw
    rw [← hwy,hw]
    exact hat.mono fun _ hz => hz.symm

omit [MeasurableEq X] in
theorem fibre_of_graph_law (hp : Measurable p) (κ : Kernel Y X) [IsMarkovKernel κ]
    (h : μ.map p ⊗ₘ κ = μ.map (fun x => (p x,x))) :
    ∀ᵐ y ∂μ.map p, ∀ᵐ x ∂κ y, y = p x := by
  apply Measure.ae_ae_of_ae_compProd (μ := μ.map p) (κ := κ)
    (p := fun q : Y × X => q.1 = p q.2)
  rw [h]
  have hm : Measurable (fun x => (p x,x)) := hp.prodMk measurable_id
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun measurable_fst (hp.comp measurable_snd))).2
  exact Filter.Eventually.of_forall fun _ => rfl

/-- Version-independent criterion for any disintegration of the joint
law of (p, id). The graph-law identity implies support and reconstruction. -/
theorem unique_on_fibres_iff_dirac_of_graph_law (hp : Measurable p)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (h : μ.map p ⊗ₘ κ = μ.map (fun x => (p x,x))) :
    UniqueOnFibres μ p ↔ ∀ᵐ y ∂μ.map p, ∃ x, κ y = Measure.dirac x := by
  have hκ : κ ∘ₘ μ.map p = μ := by
    rw [← Measure.snd_compProd,h]
    change (μ.map (fun x => (p x,x))).map Prod.snd = μ
    have hm : Measurable (fun x => (p x,x)) := hp.prodMk measurable_id
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have hs := fibre_of_graph_law hp κ h
  exact (unique_on_fibres_iff_resample hp _ hκ hs).trans (resample_iff_dirac hp _ hκ hs)

end LiMath.Measure.Fibres
end
