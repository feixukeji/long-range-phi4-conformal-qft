import ConformalPhi4.UV.Noise
import ConformalPhi4.UV.TenOrbit

/-! 在同一噪声基、同一正规化中心和同一余项空间上构造自治壳。
先扩大 K₁，再调用两种阶数的估计。 -/
open MeasureTheory Set Filter Topology Finset
namespace ConformalPhi4.BMS
open Flow Flow.FC
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {K J ε : ℝ} {σ L : ℕ}

def CovarianceData.times (A : CovarianceData K σ L ε)
    (b : ℝ) (hb : 0 ≤ b) (hj : b*K ≤ J) : CovarianceData J σ L ε where
  Γ := b • A.Γ
  C := b • A.C
  Cp := b • A.Cp
  positive S r := by
    have eq (x y : E3) : r x * r y * ((b • A.Γ : Sm) : E3 → ℝ) (x-y) =
        b * (r x * r y * (A.Γ : E3 → ℝ) (x-y)) := mul_left_comm _ _ _
    simp_rw [eq,← mul_sum]
    exact mul_nonneg hb (A.positive S r)
  reflection i x := congrArg (b * ·) (A.reflection i x)
  support x hx := (congrArg (b * ·) (A.support x hx)).trans (mul_zero _)
  derivativeL1 := by
    have eq (u : MultiIndex) (x : E3) :
        |(pa u (b • A.Γ) : E3 → ℝ) x| = b * |(pa u A.Γ : E3 → ℝ) x| := by
      rw [map_smul]
      exact (abs_mul b _).trans (by rw [abs_of_nonneg hb])
    simp_rw [eq,integral_const_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_left A.derivativeL1 hb).trans hj
  derivativeOrigin := by
    have eq (u : MultiIndex) :
        |(pa u (b • A.Γ) : E3 → ℝ) 0| = b * |(pa u A.Γ : E3 → ℝ) 0| := by
      rw [map_smul]
      exact (abs_mul b _).trans (by rw [abs_of_nonneg hb])
    simp_rw [eq,← mul_sum]
    exact (mul_le_mul_of_nonneg_left A.derivativeOrigin hb).trans hj
  gammaL1 := by
    change (∫ x, |b * (A.Γ : E3 → ℝ) x|) ≤ _
    simp_rw [abs_mul,abs_of_nonneg hb,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left A.gammaL1 hb).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hj
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  gammaOrigin := (mul_le_mul_of_nonneg_left A.gammaOrigin hb).trans hj
  covariance_split x := by
    change b * (A.C : E3 → ℝ) x = b * (A.Γ : E3 → ℝ) x +
      (L:ℝ)^(-(3-ε)/2) * (b * (A.Cp : E3 → ℝ) ((L:ℝ)⁻¹ • x))
    rw [A.covariance_split,mul_add,mul_left_comm b]
  reflection_C i x := congrArg (b * ·) (A.reflection_C i x)
  reflection_Cp i x := congrArg (b * ·) (A.reflection_Cp i x)
  shortDistance a ha x hx := by
    have aux (f : Sm) (hf : |(pa a f : E3 → ℝ) x| ≤ K) :
        |(pa a (b • f) : E3 → ℝ) x| ≤ J := by
      rw [map_smul]
      change |b * (pa a f : E3 → ℝ) x| ≤ J
      rw [abs_mul,abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left hf hb).trans hj
    exact ⟨aux _ (A.shortDistance a ha x hx).1,aux _ (A.shortDistance a ha x hx).2⟩
  scaledGamma x hx hv := by
    change |(L:ℝ)^((3-ε)/2) * (b * (A.Γ : E3 → ℝ) ((L:ℝ) • x))| ≤ _
    rw [mul_left_comm,abs_mul,abs_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left (A.scaledGamma x hx hv) hb).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg (norm_nonneg _) _)

def CovarianceData.inflate (A : CovarianceData K σ L ε) (h : K ≤ J) :
    CovarianceData J σ L ε :=
  { A with
    derivativeL1 := A.derivativeL1.trans h
    derivativeOrigin := A.derivativeOrigin.trans h
    gammaL1 := A.gammaL1.trans (mul_le_mul_of_nonneg_right h
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    gammaOrigin := A.gammaOrigin.trans h
    shortDistance := fun a ha x hx =>
      ⟨(A.shortDistance a ha x hx).1.trans h,(A.shortDistance a ha x hx).2.trans h⟩
    scaledGamma := fun x hx hv => (A.scaledGamma x hx hv).trans
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (norm_nonneg _) _)) }

end
end ConformalPhi4.BMS

namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {D : DCutoff} {t : ℝ → ℝ}

def Matched (D : DCutoff) (t : ℝ → ℝ) (N : NoiseBasis ρ) :=
  Coherent D t N ∧ ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε,
    (bump D (t ε) ht).Uniform N

theorem Shape.matched (h : Shape D t) (ρ : Mollifier R3) :
    ∃ N : NoiseBasis ρ, Matched D t N := by
  obtain ⟨N,hn,hr⟩ := h.noise ρ
  obtain ⟨lo,_,hi,ha⟩ := h.amplitude
  obtain ⟨K,hk,hc⟩ := D.autonomous_data 6
  let J := max N.K₁ (hi^2 * K)
  have hj : N.K₁ ≤ J := le_max_left _ _
  let M : NoiseBasis ρ := {N with K₁ := J, kp := N.kp.trans_le hj}
  refine ⟨M,⟨hn.1,?_⟩,?_⟩
  · intro ε he
    obtain ⟨d,hd,hg⟩ := hn.2 ε he
    refine ⟨d,⟨hd.delta,hd.rho,hd.factor,hd.moll,hd.nrm,hd.rad,hd.mass,hd.ref,?_⟩,hg⟩
    intro P L ho hl i
    obtain ⟨C,hΓ,hC,hCp,⟨u⟩⟩ := hd.cov P L ho hl i
    exact ⟨C.inflate hj,hΓ,hC,hCp,⟨⟨u.P,u.probability,u.gaussian,u.centered,u.covariance⟩⟩⟩
  intro ε he ht
  refine ⟨?_,hr ε he ht⟩
  intro L hL e he'
  obtain ⟨C,hΓ,hC,hCp,_⟩ := hc L hL e he'
  have hb : (t ε)^2 * K ≤ J :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (ha ε he).1.2 2) hk.le).trans
      (le_max_right _ _)
  let C' := C.times _ (sq_nonneg _) hb
  let D' := bump D (t ε) ht
  have heq (x) : (C'.Γ : E3 → ℝ) x =
      D'.P (scalingDimension e) (L:ℝ)⁻¹ 1 (euclid x) := by
    change (t ε)^2 * (C.Γ : E3 → ℝ) x = _
    rw [hΓ,bump_P]
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  obtain ⟨γ,hp,hg,hz,hv⟩ := D'.exists_band_law (scalingDimension e)
    (inv_pos.mpr (zero_lt_one.trans_le hl)) (inv_le_one_of_one_le₀ hl)
  refine ⟨C',funext heq,?_,congrArg ((t ε)^2 • ·) hCp,
    ⟨⟨γ,hp,hg,hz,fun x y => (hv x y).trans (heq _).symm⟩⟩⟩
  funext x
  change (t ε)^2 * (C.C : E3 → ℝ) x = _
  rw [hC,bump_P]

end
end ConformalPhi4.Flow.FC.UV
