/-
[1] 的截断测度与有限区域的临界测度给出相同的分布。
-/
import ConformalPhi4.LinkAct

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss Smear CutMeas

variable {D : CD} {ρ : Mollifier R3} {ℓ : ℝ} {a : ℝ} (ha : 0 < a)

section

variable {m : Md} {v : VB m.s} {θ : E3 → ℝ} {g μ₀ c : ℝ}

open Classical in
lemma Bx_Bxk (s : SD) : s.Bx.image (Blk.mk 0) = Bxk s.M := rfl

/-- 总的权。 -/
lemma Gu_eq (hθ : Continuous θ) (hs : ∀ y, (m.s.M : ℝ) < ‖y‖ → θ y = 0) (hV : ∀ x, v.V0 x = Vw v.P m.s.odd θ g μ₀ c x) (φ : Sm) :
    v.Gu φ = Real.exp (-∫ y, θ y * qf g μ₀ c ((φ : E3 → ℝ) y)) := by
  rw [VB.Gu, ← Real.exp_sum, Finset.sum_neg_distrib, ← Vw_sum v.P m.s.odd hθ hs φ]
  congr 2
  refine Finset.sum_congr ?_ fun x _ => by rw [hV]
  ext x; simp only [Finset.mem_image, Bxk, SD.Bx]

/-- 倾斜测度下的线性泛函。 -/
lemma tilted_lin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → ℝ} (hA : Measurable A) (hi : Integrable (fun x => Real.exp (-A x)) μ) [NeZero μ] {F : Ω → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(μ.tilted fun x => -A x) = (∫⁻ x, ENNReal.ofReal (Real.exp (-A x)) ∂μ)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (-A x)) * F x ∂μ := by
  have hZ : 0 < ∫ x, Real.exp (-A x) ∂μ := integral_exp_pos hi
  have hA' : Measurable fun x => Real.exp (-A x) := hA.neg.exp
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-A x)) := hA'.ennreal_ofReal
  have e1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-A x)) ∂μ = ENNReal.ofReal (∫ x, Real.exp (-A x) ∂μ) := (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  rw [e1, Measure.tilted, lintegral_withDensity_eq_lintegral_mul _ ((hA'.div_const _).ennreal_ofReal) hF]
  refine Eq.trans ?_ (lintegral_const_mul _ (hm.mul hF))
  refine lintegral_congr fun x => ?_
  show ENNReal.ofReal (Real.exp (-A x) / _) * F x = _
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hZ, mul_assoc]

variable {F : E3 → ℝ → ℝ} {K : Set E3}

/-- **两边的期望相同。** `𝒜` 是作用量，`O` 是积分型泛函。 -/
theorem link_lin (hD : m.s.D = D) (hρ : RhoOf D ρ ℓ) (hℓ : 0 < ℓ) (hr : Rad (D.g : E3 → ℝ)) (hn : D.Nrm) {μ : Measure (Field R3)} (hμ : IsFractionalGaussian D.Δ μ)
    (hR : (m.s.M : ℝ) < m.Rg) (hθ : Continuous θ) (hs : ∀ y, (m.s.M : ℝ) < ‖y‖ → θ y = 0) (hV : ∀ x, v.V0 x = Vw v.P m.s.odd θ g μ₀ c x)
    {A : Field R3 → ℝ} (hAm : Measurable A) (hAi : Integrable (fun φ => Real.exp (-A φ)) μ) (hA : ∀ φ, A φ = ∫ y, θ y * qf g μ₀ c (Xm ha D ρ ℓ φ y))
    (hF : Continuous (Function.uncurry F)) (hK : IsCompact K) (hFK : ∀ x, x ∉ K → ∀ t, F x t = 0) (hKR : ∀ x ∈ K, ‖x‖ < m.Rg)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ φ, H (∫ y, F y (Xm ha D ρ ℓ φ y)) ∂(μ.tilted fun φ => -A φ) = ∫⁻ φ, H (∫ y, F y ((φ : E3 → ℝ) y)) ∂(Md.gib v) := by
  have := hμ.1
  -- 二元的积分型泛函
  let F2 : E3 → ℝ → ℝ × ℝ := fun y t => (F y t, θ y * qf g μ₀ c t)
  have hF2 : Continuous (Function.uncurry F2) := hF.prodMk ((hθ.comp continuous_fst).mul ((qf_cont g μ₀ c).comp continuous_snd))
  set K2 := K ∪ Metric.closedBall (0 : E3) m.s.M with hK2
  have hK2c : IsCompact K2 := hK.union (isCompact_closedBall _ _)
  have hFK2 : ∀ x, x ∉ K2 → ∀ t, F2 x t = 0 := fun x hx t => by
    have h1 : x ∉ K := fun h => hx (Or.inl h)
    have h2 : (m.s.M : ℝ) < ‖x‖ := by
      by_contra h; exact hx (Or.inr (by rw [mem_closedBall_zero_iff]; exact not_lt.1 h))
    show (F x t, θ x * _) = _
    rw [hFK x h1, hs x h2, zero_mul]; rfl
  have hKR2 : ∀ x ∈ K2, ‖x‖ < m.Rg := fun x hx => by
    rcases hx with hx | hx
    · exact hKR x hx
    · rw [mem_closedBall_zero_iff] at hx; exact hx.trans_lt hR
  have law := obs_law ha hD hρ hℓ hr hn hμ hF2 hK2c hFK2 hKR2
  -- 分量
  have int2 : ∀ f : E3 → ℝ, Continuous f → ∫ y, F2 y (f y) = (∫ y, F y (f y), ∫ y, θ y * qf g μ₀ c (f y)) := fun f hf => by
    have c1 : Continuous fun y => F y (f y) := hF.comp (continuous_id.prodMk hf)
    have c2 : Continuous fun y => θ y * qf g μ₀ c (f y) := hθ.mul ((qf_cont g μ₀ c).comp hf)
    have i1 : Integrable fun y => F y (f y) := c1.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun y hy => hFK y hy _)
    have i2 : Integrable fun y => θ y * qf g μ₀ c (f y) := c2.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E3) m.s.M) fun y hy => by
      rw [hs y (by rwa [mem_closedBall_zero_iff, not_le] at hy), zero_mul])
    exact integral_pair i1 i2
  have mX := obs_meas1 ha (D := D) (ρ := ρ) (ℓ := ℓ) hF2
  have mY : Measurable fun u => ∫ y, F2 y ((m.φ u : E3 → ℝ) y) := (obs_meas2 hF2).comp m.φ_meas
  have key : ∀ {H' : ℝ → ℝ≥0∞}, Measurable H' → ∫⁻ φ, ENNReal.ofReal (Real.exp (-A φ)) * H' (∫ y, F y (Xm ha D ρ ℓ φ y)) ∂μ =
      ∫⁻ u, ENNReal.ofReal (v.Gu (m.φ u)) * H' (∫ y, F y ((m.φ u : E3 → ℝ) y)) ∂m.P := fun {H'} hH' => by
    let T : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-z.2)) * H' z.1
    have hT : Measurable T := measurable_snd.neg.exp.ennreal_ofReal.mul (hH'.comp measurable_fst)
    have e1 : ∀ φ, ENNReal.ofReal (Real.exp (-A φ)) * H' (∫ y, F y (Xm ha D ρ ℓ φ y)) = T (∫ y, F2 y (Xm ha D ρ ℓ φ y)) := fun φ => by rw [int2 _ (Xm_cont ha φ), hA]
    have e2 : ∀ u, ENNReal.ofReal (v.Gu (m.φ u)) * H' (∫ y, F y ((m.φ u : E3 → ℝ) y)) = T (∫ y, F2 y ((m.φ u : E3 → ℝ) y)) := fun u => by rw [int2 _ (sm_cont _), Gu_eq hθ hs hV]
    simp only [e1, e2]
    rw [← lintegral_map hT mX, law, lintegral_map hT mY]
  have hOm : Measurable fun φ => ∫ y, F y (Xm ha D ρ ℓ φ y) := obs_meas1 ha hF
  have hOm2 : Measurable fun φ : Sm => ∫ y, F y ((φ : E3 → ℝ) y) := obs_meas2 hF
  have hne : NeZero μ := inferInstance
  refine (tilted_lin hAm hAi (hH.comp hOm)).trans (Eq.trans ?_ (Md.gib_lin v (hH.comp hOm2)).symm)
  have k1 := key (H' := fun _ => 1) measurable_const
  simp only [mul_one] at k1
  have k2 := key hH
  have hκ := v.κ0
  have e3 : ∀ u, m.WW₀ v u = ENNReal.ofReal v.κc * ENNReal.ofReal (v.Gu (m.φ u)) := fun u => ENNReal.ofReal_mul hκ.le
  have hGm : Measurable fun u => ENNReal.ofReal (v.Gu (m.φ u)) := (v.Gu_meas.comp m.φ_meas).ennreal_ofReal
  have e4 : ENNReal.ofReal (Md.Zc v) = ENNReal.ofReal v.κc * ∫⁻ u, ENNReal.ofReal (v.Gu (m.φ u)) ∂m.P := by
    rw [← lintegral_const_mul _ hGm]
    exact (m.WW₀_gw v).ZZ_eq.symm.trans (lintegral_congr e3)
  have k3 : ∫⁻ u, m.WW₀ v u * H (∫ y, F y ((m.φ u : E3 → ℝ) y)) ∂m.P = ENNReal.ofReal v.κc * ∫⁻ u, ENNReal.ofReal (v.Gu (m.φ u)) * H (∫ y, F y ((m.φ u : E3 → ℝ) y)) ∂m.P := by
    refine Eq.trans (lintegral_congr fun u => ?_) (lintegral_const_mul _ (hGm.mul (hH.comp (hOm2.comp m.φ_meas))))
    rw [e3, mul_assoc]
  have hκ0 : ENNReal.ofReal v.κc ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  show (∫⁻ φ, _ ∂μ)⁻¹ * ∫⁻ φ, _ * H (∫ y, F y (Xm ha D ρ ℓ φ y)) ∂μ = _ * ∫⁻ u, m.WW₀ v u * H (∫ y, F y ((m.φ u : E3 → ℝ) y)) ∂m.P
  rw [k1, k2, k3, e4, ENNReal.mul_inv (Or.inl hκ0) (Or.inl ENNReal.ofReal_ne_top)]
  set I := ∫⁻ u, ENNReal.ofReal (v.Gu (m.φ u)) ∂m.P
  set N := ∫⁻ u, ENNReal.ofReal (v.Gu (m.φ u)) * H (∫ y, F y ((m.φ u : E3 → ℝ) y)) ∂m.P
  calc I⁻¹ * N = ((ENNReal.ofReal v.κc)⁻¹ * ENNReal.ofReal v.κc) * (I⁻¹ * N) := by rw [ENNReal.inv_mul_cancel hκ0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by ring

/-- 归一化常数的比较。 -/
theorem link_Z (hD : m.s.D = D) (hρ : RhoOf D ρ ℓ) (hℓ : 0 < ℓ) (hr : Rad (D.g : E3 → ℝ)) (hn : D.Nrm) {μ : Measure (Field R3)} (hμ : IsFractionalGaussian D.Δ μ)
    (hR : (m.s.M : ℝ) < m.Rg) (hθ : Continuous θ) (hs : ∀ y, (m.s.M : ℝ) < ‖y‖ → θ y = 0) (hV : ∀ x, v.V0 x = Vw v.P m.s.odd θ g μ₀ c x)
    {A : Field R3 → ℝ} (hAm : Measurable A) (hAi : Integrable (fun φ => Real.exp (-A φ)) μ) (hA : ∀ φ, A φ = ∫ y, θ y * qf g μ₀ c (Xm ha D ρ ℓ φ y)) :
    Md.Zc v ≤ ∫ φ, Real.exp (-A φ) ∂μ := by
  have hF : Continuous (Function.uncurry fun (y : E3) (t : ℝ) => θ y * qf g μ₀ c t) := (hθ.comp continuous_fst).mul ((qf_cont g μ₀ c).comp continuous_snd)
  have law := obs_law ha hD hρ hℓ hr hn hμ hF (isCompact_closedBall (0 : E3) m.s.M) (fun x hx t => by rw [mem_closedBall_zero_iff, not_le] at hx; rw [hs x hx, zero_mul])
    fun x hx => by rw [mem_closedBall_zero_iff] at hx; exact hx.trans_lt hR
  have mX := obs_meas1 ha (D := D) (ρ := ρ) (ℓ := ℓ) hF
  have mY : Measurable fun u => ∫ y, θ y * qf g μ₀ c ((m.φ u : E3 → ℝ) y) := (obs_meas2 hF).comp m.φ_meas
  let T : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-z))
  have hT : Measurable T := measurable_id.neg.exp.ennreal_ofReal
  have hκ := v.κ0
  have h1 : ∫⁻ φ, ENNReal.ofReal (Real.exp (-A φ)) ∂μ = ∫⁻ u, ENNReal.ofReal (v.Gu (m.φ u)) ∂m.P := by
    have e1 : ∀ φ, ENNReal.ofReal (Real.exp (-A φ)) = T (∫ y, θ y * qf g μ₀ c (Xm ha D ρ ℓ φ y)) := fun φ => by rw [hA]
    have e2 : ∀ u, ENNReal.ofReal (v.Gu (m.φ u)) = T (∫ y, θ y * qf g μ₀ c ((m.φ u : E3 → ℝ) y)) := fun u => by rw [Gu_eq hθ hs hV]
    simp only [e1, e2]
    rw [← lintegral_map hT mX, law, lintegral_map hT mY]
  have hZ : 0 ≤ ∫ φ, Real.exp (-A φ) ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [← ENNReal.ofReal_le_ofReal_iff hZ, ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ fun _ => (Real.exp_pos _).le), h1]
  refine ((m.WW₀_gw v).ZZ_eq.symm.le).trans (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_of_le_one_left (v.Gu_pos _).le ?_
  unfold VB.κc
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg v.cV0 (Nat.cast_nonneg _)))

/-- **两边的分布相同。** -/
theorem link_law (hD : m.s.D = D) (hρ : RhoOf D ρ ℓ) (hℓ : 0 < ℓ) (hr : Rad (D.g : E3 → ℝ)) (hn : D.Nrm) {μ : Measure (Field R3)} (hμ : IsFractionalGaussian D.Δ μ)
    (hR : (m.s.M : ℝ) < m.Rg) (hθ : Continuous θ) (hs : ∀ y, (m.s.M : ℝ) < ‖y‖ → θ y = 0) (hV : ∀ x, v.V0 x = Vw v.P m.s.odd θ g μ₀ c x)
    {A : Field R3 → ℝ} (hAm : Measurable A) (hAi : Integrable (fun φ => Real.exp (-A φ)) μ) (hA : ∀ φ, A φ = ∫ y, θ y * qf g μ₀ c (Xm ha D ρ ℓ φ y))
    (hF : Continuous (Function.uncurry F)) (hK : IsCompact K) (hFK : ∀ x, x ∉ K → ∀ t, F x t = 0) (hKR : ∀ x ∈ K, ‖x‖ < m.Rg) :
    (μ.tilted fun φ => -A φ).map (fun φ => ∫ y, F y (Xm ha D ρ ℓ φ y)) = (Md.gib v).map fun φ : Sm => ∫ y, F y ((φ : E3 → ℝ) y) := by
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  rw [lintegral_map hH (obs_meas1 ha hF), lintegral_map hH (obs_meas2 hF)]
  exact link_lin ha hD hρ hℓ hr hn hμ hR hθ hs hV hAm hAi hA hF hK hFK hKR hH

end

end FC

end Flow

end ConformalPhi4
