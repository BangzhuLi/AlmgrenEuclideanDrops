module

public import LiMath.Analysis.ImplicitScalar
public import Frontier.GeometricTrace
public import Frontier.GraphChord

@[expose] public section

open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {N : X → X} {p : X} {φ : X → ℝ}

/-- Joint C⁴ graph over moving hyperplanes, with a single implicit branch
recovering all nearby points of the level set by projection. -/
theorem local_level_graph (hf : ContDiffAt ℝ 4 φ p) (hz : φ p = 0)
    (hn : ContDiffAt ℝ 4 N p) (ht : inner ℝ (gradient φ p) (N p) ≠ 0) :
    ∃ s : X × X → ℝ, s (p,0) = 0 ∧ ContDiffAt ℝ 4 s (p,0) ∧
      let G := fun q : X × X => q.1 + q.2 + s q • N q.1
      ContDiffAt ℝ 4 G (p,0) ∧
      (∀ᶠ q in 𝓝 (p, (0:X)), φ (G q) = 0) ∧
      (∀ᶠ q : X × X in 𝓝 (p,p), φ q.2 = 0 →
        G (q.1, P (N q.1) (q.2-q.1)) = q.2) ∧
      (∀ᶠ y in 𝓝 p, φ y = 0 → G (y,0) = y) := by
  let T : (X × X) × ℝ → X := fun q => q.1.1 + q.1.2 + q.2 • N q.1.1
  let F := φ ∘ T
  have hT : ContDiffAt ℝ 4 T ((p,0),0) :=
    (contDiffAt_fst.fst.add contDiffAt_fst.snd).add
      (contDiffAt_snd.smul (hn.comp _ contDiffAt_fst.fst))
  have hF : ContDiffAt ℝ 4 F ((p,0),0) := by
    exact ContDiffAt.comp _ (by simpa [T] using hf) hT
  have hzero : F ((p,0),0) = 0 := by simp [F,T,hz]
  have hd : deriv (fun t => F ((p,0),t)) 0 ≠ 0 := by
    have hh : HasDerivAt (fun t : ℝ => p + t • N p) (N p) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (N p)).const_add p
    have hder : HasDerivAt (φ ∘ (fun t : ℝ => p + t • N p)) (inner ℝ (gradient φ p) (N p)) 0 :=
      (hf.differentiableAt (by decide)).hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hh (by simp)
    simpa only [F,Function.comp_def,T,add_zero] using hder.deriv.trans_ne ht
  obtain ⟨s,hs,hs4,hroot,hunique⟩ := LiMath.Analysis.implicit_scalar_unique
    (by decide) hF hzero hd
  refine ⟨s,hs,hs4,?_,hroot,?_,?_⟩
  · exact (contDiffAt_fst.add contDiffAt_snd).add (hs4.smul (hn.comp _ contDiffAt_fst))
  · let U := fun q : X × X => ((q.1,P (N q.1) (q.2-q.1)), inner ℝ (N q.1) (q.2-q.1))
    have hu : ContinuousAt U (p,p) := by
      have hn' : ContinuousAt (fun q : X × X => N q.1) (p,p) := hn.continuousAt.comp continuousAt_fst
      have hsub : ContinuousAt (fun q : X × X => q.2 - q.1) (p,p) :=
        continuousAt_snd.sub continuousAt_fst
      have hi := hn'.inner (𝕜 := ℝ) hsub
      exact (continuousAt_fst.prodMk (hsub.sub (hi.smul hn'))).prodMk hi
    have htU : Tendsto U (𝓝 (p,p)) (𝓝 ((p,0),0)) := by
      simpa only [U,sub_self,map_zero,inner_zero_right] using hu.tendsto
    filter_upwards [htU.eventually hunique] with q hq
    intro hz'
    have hrec : T (U q) = q.2 := by
      simp only [T,U,P_apply]
      abel
    have he := hq.mp (show φ (T (U q)) = 0 by rw [hrec,hz'])
    change s (q.1,P (N q.1) (q.2-q.1)) = inner ℝ (N q.1) (q.2-q.1) at he
    rw [he]
    exact hrec
  · have hc : Tendsto (fun y : X => ((y,(0:X)),(0:ℝ))) (𝓝 p) (𝓝 ((p,0),0)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [hc.eventually hunique] with y hy
    intro hy0
    have he : s (y,0) = 0 := hy.mp (by simp [F,T,hy0])
    rw [he,zero_smul,add_zero,add_zero]

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
    {V : Model.X n → Model.X n} {a : ℝ} {x : Model.X n}

/-- A locally prescribed normal suffices. The smoothness of the ambient
extension is irrelevant here, since the graph uses the local level normal. -/
theorem geometric_graph (h : StationaryGeometry g K a)
    (ho : ∀ y v, Outer K y v → V y = v) (hx : x ∈ skin K) :
    ∃ G : Model.X n × Model.X n → Model.X n, ContDiffAt ℝ 4 G (x,0) ∧
      (∀ᶠ q in 𝓝 (x, (0:Model.X n)), Outer K (G q) (V (G q))) ∧
      (∀ᶠ q : Model.X n × Model.X n in 𝓝 (x,x), q.1 ∈ skin K → q.2 ∈ skin K →
        G (q.1, P (V q.1) (q.2-q.1)) = q.2) ∧
      (∀ᶠ y in 𝓝 x, y ∈ skin K → G (y,0) = y ∧
        ∀ e, inner ℝ (V y) e = 0 → HasDerivAt (fun t : ℝ => G (y,t • e)) e 0) := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨U,φ,hu,hxU,hφ,hzero,hr,_⟩ := h.2 x (outer_on_frontier hv)
  have hf := hφ.contDiffAt (hu.mem_nhds hxU)
  have hne := (hr x hxU).2
  let M := Model.normal φ
  have hM : ContDiffAt ℝ 4 M x := by
    have hd : ContDiffAt ℝ 4 (fderiv ℝ φ) x := hf.fderiv_right (by norm_num)
    have hg : ContDiffAt ℝ 4 (gradient φ) x :=
      (InnerProductSpace.toDual ℝ (Model.X n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hd
    exact ((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg
  have ht : inner ℝ (gradient φ x) (M x) ≠ 0 := by
    unfold M
    rw [Model.normal, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  obtain ⟨s,hs,hs4,hG,hroot,hrec,hbase⟩ :=
    local_level_graph (hf.of_le (by norm_num)) hzero hM ht
  let G := fun q : Model.X n × Model.X n => q.1 + q.2 + s q • M q.1
  have hzeroG : G (x,0) = x := by simp only [G,hs,zero_smul,add_zero]
  have hout : ∀ᶠ q in 𝓝 (x,(0:Model.X n)), Outer K (G q) (V (G q)) := by
    have hGU : ∀ᶠ q in 𝓝 (x,(0:Model.X n)), G q ∈ U :=
      (show ContinuousAt G (x,0) from hG.continuousAt).eventually (hu.mem_nhds (by rwa [hzeroG]))
    filter_upwards [hroot,hGU] with q hq hU
    have hq' := (level_patch h.1 hu hφ hr hU).2.2 hq
    rwa [ho _ _ hq']
  have hskin (y) (hy : y ∈ U) (hys : y ∈ skin K) :
      φ y = 0 ∧ V y = M y ∧ Outer K y (M y) := by
    obtain ⟨w,hw⟩ := hys
    have hl := level_patch h.1 hu hφ hr hy
    have hz := hl.1.mpr (outer_on_frontier hw)
    exact ⟨hz,ho _ _ (hl.2.2 hz),hl.2.2 hz⟩
  refine ⟨G,hG,hout,?_,?_⟩
  · have hu₂ : U ×ˢ U ∈ 𝓝 (x,x) := prod_mem_nhds (hu.mem_nhds hxU) (hu.mem_nhds hxU)
    filter_upwards [hrec,hu₂] with q hq hU
    intro hy hz
    rw [(hskin _ hU.1 hy).2.1]
    exact hq (hskin _ hU.2 hz).1
  · have hp : Tendsto (fun y : Model.X n => (y,(0:Model.X n))) (𝓝 x) (𝓝 (x,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hbase,hu.mem_nhds hxU,hp.eventually (hs4.eventually (by decide)),
      hp.eventually hout.eventually_nhds] with y hy hyU hs' hnear
    intro hyK
    obtain ⟨hzy,he,hoy⟩ := hskin _ hyU hyK
    have hby : G (y,0) = y := hy hzy
    refine ⟨hby, fun e hte => ?_⟩
    let u : ℝ → Model.X n × Model.X n := fun t => (y,t • e)
    have hu0 : u 0 = (y,0) := by simp [u]
    have hu' : ContDiffAt ℝ 4 u 0 :=
      contDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const)
    have hs'0 : DifferentiableAt ℝ (s ∘ u) 0 := by
      apply ContDiffAt.differentiableAt (n := 4) _ (by decide)
      exact ContDiffAt.comp 0 (by rw [hu0]; exact hs') hu'
    let b := deriv (s ∘ u) 0
    have hder : HasDerivAt (G ∘ u) (e + b • M y) 0 := by
      have hd : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y
      exact hd.add (hs'0.hasDerivAt.smul_const (M y))
    have htU : Tendsto u (𝓝 0) (𝓝 (y,0)) := hu0 ▸ hu'.continuousAt.tendsto
    have hmem : ∀ᶠ t in 𝓝 (0:ℝ), (G ∘ u) t ∈ K :=
      (htU.eventually hnear).mono fun _ hq => hq.1
    have h₀ : Outer K ((G ∘ u) 0) (M y) := by rwa [Function.comp_apply,hu0,hby]
    have heq := outer_tangent h₀ hmem hder
    rw [he] at hte
    rw [inner_add_right, hte, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hoy.2.1, one_pow, mul_one] at heq
    rw [heq,zero_smul,add_zero] at hder
    exact hder

end Crossing.Contact
end
