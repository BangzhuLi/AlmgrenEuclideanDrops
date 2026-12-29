module

public import Frontier.ShortChord

@[expose] public section

/-! Second derivative of the affine function plus the weighted sphere gap
along the moving contact. Both weight-derivative terms cancel at contact. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {u : X} {N : X → X} {D : X →L[ℝ] X} {R : ℝ}

theorem ray_test_jet {Y V : ℝ → X} {a : X} {r s : ℝ → ℝ} {b e m : ℝ}
    (hD : HasFDerivWithinAt N D (skin K) (Y 0))
    (he : ∀ y ∈ K, ‖y + u‖ ≤ R) (hy : Y 0 + u = R • N (Y 0))
    (hy' : ‖Y 0 + u‖ = R) (ha : HasDerivAt V a 0) (hb : HasDerivAt s b 0)
    (hnear : ∀ᶠ t in 𝓝 (0:ℝ), Outer K (Y t) (N (Y t)) ∧
      HasDerivAt Y (V t) t ∧ HasDerivAt r (s t) t) :
    ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt (fun t => e + t * m + r t * ballGap R u (Y t)) (d t) t) ∧
      HasDerivAt d (r 0 * q (bend D R) (V 0)) 0 := by
  refine ⟨fun t => m + (s t * ballGap R u (Y t) +
    r t * (-inner ℝ (Y t + u) (V t))), ?_, ?_⟩
  · filter_upwards [hnear] with t ht
    have hlin := ((hasDerivAt_id' t).mul_const m).const_add e
    rw [one_mul] at hlin
    exact hlin.add (ht.2.2.mul (ballGap_first R u ht.2.1))
  · obtain ⟨_,hV,hs⟩ := hnear.self_of_nhds
    have hacc := tangent_accel hD (hnear.mono fun _ h => ⟨h.1,h.2.1⟩) ha
    have hzero := gap_stationary he hy' (hnear.mono fun _ h => h.1.1) hV
    have hval : ballGap R u (Y 0) = 0 := by simp [ballGap, hy']
    have h₁ := hb.mul (ballGap_first R u hV)
    have h₂ := hs.mul (ballGap_second u hV ha rfl)
    have hd := (h₁.add h₂).const_add m
    rw [hval, hzero, contact_gap_second hy hacc] at hd
    simp only [mul_zero, zero_add] at hd
    exact hd

end Crossing.Contact
end
