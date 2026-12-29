module

public import Frontier.CapTransfer

@[expose] public section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}

theorem convex_min_spread (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) :
    ∃ b : ℝ, 0 < b ∧ CapSpread K b 1 := by
  obtain ⟨C,hC,hinner⟩ := convex_min_inner hn hv hg hm
  exact cap_spread_of_gain hm.1 (convex_min_properties hn hv hg hm).1.2.1.2
    hC.le hinner (cap_test_gain hn hm.1 hC.le)

theorem convex_min_rolling (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r := by
  obtain ⟨b,hb,h⟩ := convex_min_spread hn hv hg hm
  exact inner_spheres_of_cap_spread hm.1 hb one_pos h

theorem convex_min_normals (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧
    ∃ N : Model.X n → Model.X n, (∀ p ∈ frontier K, Outer K p (N p)) ∧
      (∀ p u, Outer K p u → u = N p) ∧
      ∀ p ∈ frontier K, ∀ q ∈ frontier K, r * ‖N p - N q‖ ≤ ‖p-q‖ := by
  obtain ⟨r,hr,h⟩ := convex_min_rolling hn hv hg hm
  exact ⟨r,hr,h,inner_spheres_normal hm.1 h hr⟩

end Crossing.Contact
end
