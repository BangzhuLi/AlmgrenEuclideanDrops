module

public import Frontier.Jacobian
public import Mathlib.MeasureTheory.Measure.AEMeasurable

@[expose] public section

/-! Common-set extraction and composition for R22, equation (inverse).
No target inverse derivative or determinant identity is assumed. -/
open Set MeasureTheory MeasureTheory.Measure Filter
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : Set X}

/-- Extract a Borel core even if the pointwise predicate is not Borel. -/
theorem core_of_ae {P : X → Prop} (hk : MeasurableSet K) (h : ∀ᵐ x ∂μ.restrict K, P x) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ K ∧ S =ᵐ[μ] K ∧ ∀ x ∈ S, P x := by
  have hx := ae_imp_of_ae_restrict h
  rw [ae_iff] at hx
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null hx
  refine ⟨K \ N, hk.diff hm, sdiff_subset, ?_, ?_⟩
  · have ha : ∀ᵐ x ∂μ, x ∉ N := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hn
    filter_upwards [ha] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · intro x hx
    by_contra h'
    exact hx.2 (hN (fun h => h' (h hx.1)))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [BorelSpace X] [μ.IsAddHaarMeasure] {E V W : Set X}
    {p T q : X → X} {G H U : X → X →L[ℝ] X}

/-- Compose the forward map T with p. V and W are the sets on which
the two gradient representatives have relative derivatives. They need
not be open, nor is pointwise regularity on the whole source required. -/
theorem transport_identities (B : X → X →ₗ[ℝ] ℝ)
    (hk : MeasurableSet K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hi : InjOn p K) (hp : AEMeasurable p (μ.restrict K))
    (ht : AEMeasurable T ((μ.restrict K).map p))
    (hpush : ((μ.restrict K).map p).map T = μ.restrict E)
    (hinv : ∀ᵐ u ∂(μ.restrict K).map p, q (T u) = u)
    (hg : ∀ᵐ x ∂μ.restrict K, HasFDerivWithinAt p (G x) K x ∧
      ∀ v : X, v ≠ 0 → 0 < B (G x v) v)
    (htd : ∀ᵐ u ∂(μ.restrict K).map p, u ∈ V ∧ HasFDerivWithinAt T (H u) V u ∧
      ∀ v : X, 0 ≤ B v (H u v))
    (hqd : ∀ᵐ y ∂μ.restrict E, y ∈ W ∧ HasFDerivWithinAt q (U y) W y) :
    (μ.restrict K).map (T ∘ p) = μ.restrict E ∧
      ∀ᵐ x ∂μ.restrict K, q (T (p x)) = p x ∧ ((H (p x)).comp (G x)).det = 1 ∧
        (U (T (p x))).comp ((H (p x)).comp (G x)) = G x := by
  have hmap := (AEMeasurable.map_map_of_aemeasurable ht hp).symm.trans hpush
  have hy := ht.comp_aemeasurable hp
  have hyE := ae_restrict_mem (μ := μ) he
  rw [← hmap] at hyE hqd
  have hin := ae_of_ae_map hp hinv
  obtain ⟨S, hS, hsk, hf, good⟩ := core_of_ae hk
    (hg.and ((ae_of_ae_map hp htd).and (hin.and ((ae_of_ae_map hy hyE).and
      (ae_of_ae_map hy hqd)))))
  refine ⟨hmap, hin.and ?_⟩
  refine factored_identities (p := p) (Y := T ∘ p) (q := q) (G := G) (U := U)
    H B hc hint hS hsk hf (fun _ hx => (good _ hx).2.2.2.1)
    hi (fun _ hx => (good _ hx).2.2.1) hmap ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (good x hx).2.1.2.1.comp x ((good x hx).1.1.mono hsk)
      (fun _ hz => (good _ hz).2.1.1)
  · rintro _ ⟨x, hx, rfl⟩
    apply (good x hx).2.2.2.2.2.mono
    rintro _ ⟨z, hz, rfl⟩
    exact (good z hz).2.2.2.2.1
  · exact fun _ hx => (good _ hx).1.1.mono hsk
  · exact fun _ hx => (good _ hx).1.2
  · exact fun _ hx => (good _ hx).2.1.2.2

end Crossing.Jacobian

