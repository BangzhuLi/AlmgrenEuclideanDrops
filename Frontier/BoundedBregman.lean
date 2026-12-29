module

public import Frontier.ConvexMinComparison
public import Frontier.BoundedDrops
public import Frontier.TranslationEquality
public import Frontier.MinProperties

@[expose] public section

/-! General finite potentials and almost everywhere bounded targets. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E : Set (Model.X n)} {m : ℝ}

/-- Quantitative comparison for every convex-class minimizer against any
bounded competitor. In particular the plan and the unshifted real
Bregman integral are produced at the same time. -/
theorem convex_min_bounded_plan (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (he : Bornology.IsBounded E) (hf : Model.adm v E) :
    ∃ π, Model.coupling K E π ∧ Integrable (bregmanCost g) π ∧
      Model.energy g K + ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) ≤ Model.energy g E ∧
      Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
      (StrictConvexOn ℝ univ g → Model.energy g E ≤ Model.energy g K → E =ᵐ[volume] K) := by
  obtain ⟨π,hπ,hi,hc⟩ := convex_min_bounded_comparison hn hv hg hm he hf.2.1
    (hf.2.2.trans hm.2.1.symm)
  obtain ⟨hk,hI,_,_⟩ := convex_min_properties hn hv hg hm
  have hcont : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  have hJ : IntegrableOn g E :=
    (hcont.continuousOn.integrableOn_compact he.isCompact_closure).mono_set subset_closure
  exact ⟨π,hπ,energy_of_linear_comparison hg.1 (potential_bddBelow hg) hk.2.1 hf.2.1
    hm.1.1.measure_lt_top.ne he.measure_lt_top.ne hI hJ hπ hi hc⟩

/-- Arbitrary null modifications of bounded targets are allowed. -/
theorem convex_min_ae_bounded (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (he : ∃ T, Bornology.IsBounded T ∧ E =ᵐ[volume] T) (hf : Model.adm v E) :
    Model.energy g K ≤ Model.energy g E ∧
    Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
    (StrictConvexOn ℝ univ g → Model.energy g E ≤ Model.energy g K → E =ᵐ[volume] K) := by
  obtain ⟨T,hT,hET⟩ := he
  let F := E ∩ closure T
  have hEF : E =ᵐ[volume] F := by
    filter_upwards [hET] with x hx
    change (x ∈ E) = (x ∈ E ∩ closure T)
    exact propext ⟨fun h => ⟨h,subset_closure (hx ▸ h)⟩,fun h => h.1⟩
  have hF : Model.adm v F := by
    refine ⟨hv,⟨hf.2.1.1.inter isClosed_closure.measurableSet,?_⟩,?_⟩
    · rw [← perimeter_congr_ae hEF]
      exact hf.2.1.2
    · exact (measure_congr hEF).symm.trans hf.2.2
  obtain ⟨_,_,_,_,hc,hu⟩ := convex_min_bounded_plan hn hv hg hm
    (hT.closure.subset (inter_subset_right (s := E))) hF
  rw [energy_congr_ae g hEF,bregman_target_congr_ae g K hEF]
  exact ⟨(le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans hc,hc,
    fun hs hl => hEF.trans (hu hs hl)⟩

theorem uniform_convex_min_square (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.uniform g m) (hm : Model.convexMin g v K)
    (he : ∃ T, Bornology.IsBounded T ∧ E =ᵐ[volume] T) (hf : Model.adm v E) :
    Model.energy g K + ((ENNReal.ofReal (m / 2) * Model.squareCost K E : ℝ≥0∞) : EReal) ≤
      Model.energy g E ∧ (Model.energy g E ≤ Model.energy g K → E =ᵐ[volume] K) := by
  obtain ⟨_,hc,hu⟩ := convex_min_ae_bounded hn hv (uniform_potential hg) hm he hf
  exact ⟨(add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (squareCost_le_bregman hg K E))).trans hc,hu (uniform_strict_convex hg)⟩

end Crossing.Contact
end
