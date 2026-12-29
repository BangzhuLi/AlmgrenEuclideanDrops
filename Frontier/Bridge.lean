module

public import Frontier.PairSpectrum
public import Frontier.Root
public import Frontier.Diagonal

@[expose] public section

/-! The transport identities imply the whole spectral comparison in the
original space, with no diagonal data or matrix roots as inputs. -/
namespace Crossing.MetricOT
open LiMath.Geometry.StressMetric
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X]

theorem spectral_pair {G H U : Module.End ℝ X}
    (hg : G.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (G x) x)
    (hh : H.IsSymmetric) (hHp : ∀ x, 0 ≤ inner ℝ x (H x))
    (hd : LinearMap.det (H * G) = 1) (hu : U * (H * G) = G) :
    SpectralPair G H U := by
  obtain ⟨S, hs, hspos, hsg, hsunit⟩ := positive_root hg hp
  obtain ⟨R, hsr⟩ := hsunit.exists_right_inv
  have hrs : R * S = 1 := hsunit.mul_left_cancel (by rw [← mul_assoc, hsr, one_mul, mul_one])
  obtain ⟨hm, hmS, hmpos⟩ := conjugate_forward hs hsr hsg hh hHp
  have hdet := (conjugate_det hrs (H * G)).trans hd
  obtain ⟨e, w, he, hw, hprod⟩ := eigen_data hmS hmpos hdet
  obtain ⟨N, hn, hn', hgn, hinv, hdn⟩ := recover_inverse hrs hsr hsg hu hd
  have hhat : (S * N * R) * (S * (H * G) * R) = 1 := by
    rw [← conjugate_mul hrs, hn, mul_one, hsr]
  have hhat' : (S * (H * G) * R) * (S * N * R) = 1 := by
    rw [← conjugate_mul hrs, hn', mul_one, hsr]
  obtain ⟨hi, hpos, hinvpos⟩ := paired_positive e w he hw hhat
  refine ⟨S, R, N, e, w, hs, hspos, hsg, hsr, hrs, inverse_symmetric hs hsr,
    hn, hn', hgn, hdn, hm, hinv, hmS, inverse_symmetric hmS hhat', hpos, hinvpos,
    he, hi, hw, hprod, ?_⟩
  intro L b c hl hb hc
  exact ⟨conjugate_lower hl hs hsg hsr, shifted_stress hl hs hsg hsr hc,
    compare_frame e w hs hsr hrs hsg he hn hw hprod hl hb hc⟩

end Crossing.MetricOT

