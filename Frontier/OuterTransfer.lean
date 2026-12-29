module

public import Frontier.ExteriorLayer

@[expose] public section

/-! Transfer the exterior first moment under a one-sided source change.
Only the outer collar is used. The translation stays fixed. -/
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S E : Set (Model.X n)} {η : ℝ}

theorem signedSupport_of_outer_inclusion (hn : 1 ≤ n) (hk : Model.body K)
    (hs : Model.body S) (hi : S ⊆ {x | signedSupport K x ≤ η}) (z : Model.X n) :
    signedSupport K z ≤ signedSupport S z + η := by
  obtain ⟨u,hu,he⟩ := signedSupport_max hn hk z
  obtain ⟨x,hx,hw,_⟩ := bodySupport_max hs u
  have hh : signedSupport K x ≤ η := hi hx
  linarith only [he, hw, (le_signedSupport hk hu x).trans hh, le_signedSupport hs hu z]

theorem outerHeight_collar_integral (hn : 1 ≤ n) (hk : Model.body K) (hs : Model.body S)
    (hη : 0 ≤ η) (hi : S ⊆ {x | signedSupport K x ≤ η}) (he : volume E ≠ ⊤)
    (u : Model.X n) :
    (∫ y in E, outerHeight K u y) ≤ (∫ y in E, outerHeight S u y) + volume.real E * η := by
  have ht := outerHeight_integrable hn hs he u
  have hc : IntegrableOn (fun _ : Model.X n => η) E volume := integrableOn_const he
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_add ht hc]
  refine integral_mono (outerHeight_integrable hn hk he u) (ht.add hc) ?_
  intro y
  have h := signedSupport_of_outer_inclusion hn hk hs hi (y-u)
  change outerHeight K u y ≤ outerHeight S u y + η
  unfold outerHeight
  rw [← min_add_add_right, ← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hη)
    (max_le_max (le_add_of_nonneg_right hη) h)

end Crossing.Contact
end
