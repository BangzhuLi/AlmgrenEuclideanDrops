module

public import Frontier.TubeLocal

@[expose] public section

/-! Surface-a.e. predicates hold at the feet of almost all points of the whole open collar. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

theorem normalFoot_ae_collar (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) {Q : Model.X n → Prop}
    (ha : ∀ᵐ p ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K), Q p) :
    ∀ᵐ x ∂volume, -(r/2) < signedSupport K x → Q (normalFoot K x) := by
  classical
  have hK := hk.1.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans hk.1.isClosed.closure_subset)
  obtain ⟨s,hsub,hcov⟩ := hK.elim_nhds_subcover (fun p => ball p (r/4))
    (fun p _ => ball_mem_nhds p (by positivity))
  let A := fun (i : ↥s) (k : ℕ) => {x | -(r/2) < signedSupport K x ∧
    |signedSupport K x| ≤ k ∧ normalFoot K x ∈ ball (i : Model.X n) (r/4) ∧
    ¬Q (normalFoot K x)}
  have hzero (i : ↥s) (k : ℕ) : volume (A i k) = 0 := by
    obtain ⟨u,hp⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 (hsub i i.property)
    exact normalFoot_local_null hn hk hr hs hp ha (Nat.cast_nonneg k)
  apply ae_iff.mpr
  refine measure_mono_null ?_ (measure_iUnion_null fun i => measure_iUnion_null (hzero i))
  intro x hx
  obtain ⟨hd,hbad⟩ := not_imp.mp hx
  obtain ⟨i,hi,hnear⟩ := mem_iUnion₂.mp (hcov (normalFoot_collar hn hk hr hs hd).1)
  obtain ⟨k,hk'⟩ := exists_nat_gt |signedSupport K x|
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨k,hd,hk'.le,hnear,hbad⟩⟩

theorem normalFoot_ae (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) {Q : Model.X n → Prop}
    (ha : ∀ᵐ p ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K), Q p) :
    ∀ᵐ x ∂volume.restrict {x | |signedSupport K x| < r/4}, Q (normalFoot K x) := by
  apply (ae_restrict_iff' (isOpen_lt (continuous_signedSupport hn hk).abs
    (continuous_const (y := r/4))).measurableSet).mpr
  filter_upwards [normalFoot_ae_collar hn hk hr hs ha] with x hx h
  exact hx (by linarith [(abs_lt.mp h).1])

end Crossing.Contact
end
