import Frontier.GlueOpen

/-! One global scalar trace on the interior of the effective domain.
Its zero extension to the ambient space need only be sigma finite. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

variable {H : Model.X n → Model.X n →L[ℝ] Model.X n}

theorem convex_open_trace (hc : ConvexOn ℝ S ψ)
    (hh : ∀ᵐ y ∂volume.restrict (interior S), HessianAt ψ (H y) y) :
    ∃ m : Measure (Model.X n), SigmaFinite m ∧ m (interior S)ᶜ = 0 ∧
      TraceMeasureOn (interior S) ψ m ∧ m.singularPart volume ⟂ₘ volume ∧
      ∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ interior S →
        m V < ⊤ ∧ m.restrict V = (m.singularPart volume).restrict V +
          (volume.restrict V).withDensity
            (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)) := by
  have hchart (V : Set (Model.X n)) (ho : IsOpen V) (hk : IsCompact (closure V))
      (hi : closure V ⊆ interior S) :=
    convex_trace_split hc ho hk hi (ae_mono
      (Measure.restrict_mono (subset_closure.trans hi) le_rfl) hh)
  let P := fun U m => TraceMeasureOn U ψ m
  have ex (V) (ho : IsOpen V) (hk : IsCompact (closure V)) (hi : closure V ⊆ interior S) :
      ∃ μ : Measure (Model.X n), μ.Regular ∧ P V μ := by
    obtain ⟨μ,hμ,ht,_⟩ := hchart V ho hk hi
    exact ⟨μ,inferInstance,ht⟩
  have hu (V U) (hv : IsOpen V) (hs : IsOpen U) (μ ν : Measure (Model.X n))
      (_ : μ.Regular) (_ : ν.Regular) (h : P V μ) (k : P U ν) :
      μ.restrict (V ∩ U) = ν.restrict (V ∩ U) :=
    TraceMeasureOn.unique_overlap h k hv hs
  obtain ⟨m,hm,hz,he⟩ := positive_glue_open isOpen_interior P ex hu
  refine ⟨m,hm,hz,?_,Measure.mutuallySingular_singularPart _ _,?_⟩
  · intro f hf hfc hs
    obtain ⟨V,ho,hV,hi,hk⟩ := exists_open_between_and_isCompact_closure
      (show IsCompact (tsupport f) from hfc) isOpen_interior hs
    obtain ⟨μ,hμ,ht,_⟩ := hchart V ho hk hi
    obtain ⟨ii,ie⟩ := ht f hf hfc hV
    have hzero : ∀ y ∉ V, f y = 0 :=
      fun y hy => notMem_tsupport_iff_eventuallyEq.mp (mt (@hV y) hy) |>.eq_of_nhds
    refine ⟨ii,?_⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      he V ho (subset_closure.trans hi) μ inferInstance ht,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero,ie]
  intro V ho hk hi
  obtain ⟨μ,hμ,ht,_,hs⟩ := hchart V ho hk hi
  have e := he V ho (subset_closure.trans hi) μ inferInstance ht
  have ev : m V = μ V := by
    simpa only [Measure.restrict_apply_univ] using congrArg
      (fun a : Measure (Model.X n) => a univ) e
  refine ⟨ev.trans_lt ((measure_mono subset_closure).trans_lt hk.measure_lt_top),?_⟩
  rw [e,singular_restrict_congr e,hs]

end Crossing.Contact
end
