module

public import Frontier.AlignedPairs

@[expose] public section

/-! A compactness argument for moving monotone graphs (Paper I §10.1).
Normalize the deviation from the limiting graph and retain its reciprocal
length. Bounded and escaping values are treated in the same compact set. -/
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U C : Set (Model.X n)}
  {f g : Model.X n → Model.X n}
  {F : ℕ → Model.X n → Model.X n}
  {R : ℕ → Model.X n → Model.X n → Prop}

/-- An abstract monotone comparison only with suitable reference pairs.
The functions `F j` may vary as well. No a priori bounds on graph values
and no compactness of a target or target support occur in the hypotheses. -/
theorem monotone_graph_uniform
    (hc : IsCompact C) (hcu : C ⊆ U)
    (hF : ∀ {k : ℕ → ℕ} {z : ℕ → Model.X n} {x : Model.X n}, x ∈ U →
      Tendsto k atTop atTop → Tendsto z atTop (𝓝 x) →
      Tendsto (fun j => F (k j) (z j)) atTop (𝓝 (f x)))
    (hg : ContinuousOn g U)
    (hsep : ∀ x ∈ U, ∀ d : Model.X n, ‖d‖ = 1 → ∀ b : ℝ, 0 ≤ b →
      ∃ w ∈ U, ⟪f x - f w, d + b • (g x - g w)⟫ < 0)
    (href : ∀ w ∈ U, ∃ u v : ℕ → Model.X n, Tendsto u atTop (𝓝 (f w)) ∧
      Tendsto v atTop (𝓝 (g w)) ∧
      ∀ j, ∀ z ∈ C, ∀ y, R j z y → 0 ≤ ⟪F j z - u j, y - v j⟫)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z ∈ C, ∀ y, R j z y → ‖y - g z‖ < ε := by
  by_contra h
  obtain ⟨k,ht,hk⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  push Not at hk
  choose z hz y hy he using hk
  let B := fun j => ‖y j - g (z j)‖⁻¹
  let D := fun j => B j • (y j - g (z j))
  have hnorm (j) : 0 < ‖y j - g (z j)‖ := hε.trans_le (he j)
  have hB (j) : B j ∈ Icc (0:ℝ) ε⁻¹ :=
    ⟨(inv_pos.mpr (hnorm j)).le, (inv_le_inv₀ (hnorm j) hε).mpr (he j)⟩
  have hD (j) : D j ∈ sphere (0 : Model.X n) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold D B
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hnorm j)),
      inv_mul_cancel₀ (hnorm j).ne']
  obtain ⟨⟨x,d,b⟩,⟨hx,hd,hb⟩,s,hs,hlim⟩ :=
    (hc.prod ((isCompact_sphere (0 : Model.X n) 1).prod
      (isCompact_Icc (a := (0:ℝ)) (b := ε⁻¹)))).tendsto_subseq
      (x := fun j => (z j, D j, B j)) (fun j => ⟨hz j,hD j,hB j⟩)
  rw [mem_sphere,dist_zero_right] at hd
  have hxU := hcu hx
  obtain ⟨w,hw,hneg⟩ := hsep x hxU d hd b hb.1
  obtain ⟨u,v,hu,hv,hR⟩ := href w hw
  have hs' := hs.tendsto_atTop
  have hk' := ht.comp hs'
  have hx' : Tendsto (fun j => z (s j)) atTop (𝓝 x) := hlim.fst_nhds
  have hd' : Tendsto (fun j => D (s j)) atTop (𝓝 d) := hlim.snd_nhds.fst_nhds
  have hb' : Tendsto (fun j => B (s j)) atTop (𝓝 b) := hlim.snd_nhds.snd_nhds
  have hg' := (hg x hxU).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx',Eventually.of_forall fun j => hcu (hz (s j))⟩)
  have hh := ((hF hxU hk' hx').sub (hu.comp hk')).inner (𝕜 := ℝ)
    (hd'.add (hb'.smul (hg'.sub (hv.comp hk'))))
  apply hneg.not_ge
  refine ge_of_tendsto' hh ?_
  intro j
  change 0 ≤ ⟪F (k (s j)) (z (s j)) - u (k (s j)),
    D (s j) + B (s j) • (g (z (s j)) - v (k (s j)))⟫
  unfold D
  rw [← smul_add,sub_add_sub_cancel,real_inner_smul_right]
  exact mul_nonneg (hB _).1 (hR _ _ (hz _) _ (hy _))

end Crossing.Contact
end
