module

public import Frontier.RealizeInverse
public import Frontier.BoundedInverse
public import Frontier.WeakLocal
public import Frontier.DisplacementInclusion
public import Frontier.TranslateInclusion

@[expose] public section

/-! Rigidity for the actual inverse transports of Bregman equality.
A single averaging cluster works on the whole target, without boundary
regularity or a nonsingularity assumption on distributional Hessians. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {v : ℝ} {g : Model.X n → ℝ}

theorem body_equality_translate (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hb : Model.body E) (he : Model.adm v E)
    (heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E) :
    Model.translate K E := by
  obtain ⟨S,d,p,s,r,η,hs,_,hd,hS,hη,hsub⟩ :=
    fixed_target_defects_strong hn hv hg hm he hb.1.isBounded heq
  choose D j h ψ hw using fun i =>
    exists_weak_inverse (hS i).1 (hS i).2.2.2.1 hb.1.isBounded he.2.1 (hS i).2.2.2.2
  have hweak := localWeakDisplacement_of_weakInverse hb hn
    (fun _ hy => interior_subset_support_hull E hy) hs hd
    (fun i => ⟨(hS i).1,(hS i).2.2.1,(hS i).2.2.2.1⟩) hw
  obtain ⟨M,hM⟩ := hb.1.exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  have hbnd i := (hw i).bounded_target (hS i).2.2.2.1 hb hM
  refine translate_of_inclusion hm.1 hb (he.2.2.trans hm.2.1.symm)
    (exists_displacement_inclusion (by omega) hb hm.1 (fun i => (hbnd i).1)
      hweak (fun i => (hbnd i).2) hη ?_)
  exact fun i => (hw i).inside.mono fun _ hy => hsub i hy

/-- Necessity for an arbitrary admissible finite-energy comparison set,
including unbounded representatives. -/
theorem equality_translate (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E) :
    Model.translate K E := by
  obtain ⟨F,hF,ha,had,_,heF⟩ := equality_body_reduction hn hv hg hm he hfin heq
  obtain ⟨a,ht⟩ := body_equality_translate hn hv hg hm hF had heF
  exact ⟨a,ha.trans ht⟩

end Crossing.Contact
end
