module

public import Frontier.LevelRay

@[expose] public section

/-! Simple consequences of the local defining function. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {N : X → X} {y z v n : X} {c : ℝ}

theorem arc_of_ray (hray : RayChart K N y z) (hz : inner ℝ (N y) (z-y) < 0)
    (hv : inner ℝ (N y) v = 0) : Arc K N y v := by
  obtain ⟨Y,V,a,r,s,b,hy,hr,ha,_,hnear⟩ := hray 1 one_pos v
  have h0 := hnear.self_of_nhds
  have ht := outer_tangent h0.1 (hnear.mono fun _ h => h.1.1) h0.2.1
  rw [hy] at ht
  have he := ray_velocity hy hr h0.2.1 h0.2.2.1 (hnear.mono fun _ h => h.2.2.2)
  rw [one_smul] at he
  have hx := congrArg (inner ℝ (N y)) he
  rw [ht,inner_add_right,hv,zero_add,real_inner_smul_right] at hx
  have hs := (mul_eq_zero.mp hx.symm).resolve_right hz.ne
  rw [hs,zero_smul,add_zero] at he
  exact ⟨Y,V,a,hy,he,ha,hnear.mono fun _ h => ⟨h.1,h.2.1⟩⟩

theorem transverse_of_support (hc : 0 < c)
    (h : c * ‖z-y‖^2 ≤ inner ℝ n (y-z)) (hne : z ≠ y) : inner ℝ n (z-y) < 0 := by
  have hp := mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  rw [← neg_sub z y,inner_neg_right] at h
  exact neg_pos.mp (hp.trans_le h)

end Crossing.Contact
end
