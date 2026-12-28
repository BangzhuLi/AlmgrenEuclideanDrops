import Frontier.PhaseGap
import LiMath.Geometry.ConeCover

/-! A countable compact cover with arbitrarily small cone aperture. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {δ : ℝ}

theorem reduced_secant_scale (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ ρ : Model.X n → ℝ, (∀ x ∈ reducedBoundary E, 0 < ρ x) ∧
      ∀ x ∈ reducedBoundary E, ∀ y ∈ reducedBoundary E,
        dist x y < ρ x → dist x y < ρ y →
        |inner ℝ (y-x) (outerNormal E x)| ≤ 2*δ*dist x y := by
  obtain ⟨c,hc,H⟩ := phase_volume_density hn
  have hall : ∀ x ∈ reducedBoundary E, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ r : ℝ, 0 < r → r < ρ →
        PhasePairBound E x (outerNormal E x) r ((c*δ^n)^2) ∧
        ∀ J ∈ ({E,Eᶜ} : Set (Set (Model.X n))),
          c*(δ*r)^n < volume.real (J ∩ ball x (δ*r)) := by
    intro x hx
    obtain ⟨R,hR,hp⟩ := H he hv x hx
    obtain ⟨b,hb,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (ordered_pair_small hn he hv hx (show 0 < (c*δ^n)^2 by positivity))
    refine ⟨min R b, lt_min hR hb, ?_⟩
    intro r hr h
    exact ⟨hq ⟨hr,(lt_min_iff.mp h).2⟩,hp _ (mul_pos hd hr)
      ((mul_le_of_le_one_left hr.le hd').trans_lt (lt_min_iff.mp h).1)⟩
  choose! ρ hρ hlocal using hall
  refine ⟨ρ,hρ,?_⟩
  intro x hx y hy hs ht
  by_cases hxy : x = y
  · simp [hxy]
  have hr := dist_pos.mpr hxy
  obtain ⟨h,hl⟩ := hlocal x hx _ hr hs
  have hr' := (hlocal y hy _ hr ht).2
  have hx' : dist x x ≤ dist x y := by rw [dist_self]; exact hr.le
  have hy' : dist y x ≤ dist x y := (dist_comm _ _).le
  have hw := (reduced_normal_limit hx).1
  have h1 := h.no_gap he.1 hw hr hc hd hd' hx' hy'
    (hl Eᶜ (by simp)) (hr' E (by simp))
  have h2 := h.no_gap he.1 hw hr hc hd hd' hy' hx'
    (hr' Eᶜ (by simp)) (hl E (by simp))
  rw [← neg_sub y x,inner_neg_left] at h2
  exact abs_le.mpr ⟨by linarith,h1.le⟩

theorem reduced_compact_cone_cover (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ (I : Set (ℕ × ℕ × ℕ)) (K : I → Set (Model.X n)) (v : I → Model.X n),
      reducedBoundary E ⊆ ⋃ i, K i ∧
      ∀ i, IsCompact (K i) ∧ ‖v i‖ = 1 ∧
        ∀ x ∈ K i, ∀ y ∈ K i, |inner ℝ (y-x) (v i)| ≤ δ * dist x y := by
  obtain ⟨ρ,hp,hs⟩ := reduced_secant_scale hn he hv
    (by positivity : 0 < δ/4) (by linarith)
  have hc := LiMath.Geometry.compact_cone_cover (N := outerNormal E) (show 0 < 2*(δ/4) by positivity)
    (fun _ hx => (reduced_normal_limit hx).1) hp hs
  rw [show 2 * (2 * (δ/4)) = δ by ring] at hc
  exact hc

end Crossing.Contact
end
