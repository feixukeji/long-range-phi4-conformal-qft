/-
定理 F：参数固定，区域趋于无穷时特征泛函收敛，极限与截断无关。
-/
import ConformalPhi4.FamE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace Md

section

variable {m : Md} (v : VB m.s)

/-- **区域有限的临界测度**，在光滑场的空间上。 -/
noncomputable def gib : Measure Sm := (ENNReal.ofReal (Zc v))⁻¹ • ((m.P.withDensity (m.WW₀ v)).map m.φ)

instance gib_prob : IsProbabilityMeasure (gib v) := ⟨by
  have hZ := Zc_pos v
  rw [gib, Measure.smul_apply, Measure.map_apply m.φ_meas MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, (m.WW₀_gw v).ZZ_eq, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top⟩

lemma gib_lin {F : Sm → ℝ≥0∞} (hF : Measurable F) : ∫⁻ φ, F φ ∂(gib v) = (ENNReal.ofReal (Zc v))⁻¹ * ∫⁻ u, m.WW₀ v u * F (m.φ u) ∂m.P := by
  rw [gib, lintegral_smul_measure, lintegral_map hF m.φ_meas, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul _ (m.WW₀_gw v).meas (hF.comp m.φ_meas)

lemma gib_EP {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) (h0 : ∀ φ, 0 ≤ 𝒪 φ) : ∫ φ, 𝒪 φ ∂(gib v) = EP v 𝒪 := by
  have hZ := Zc_pos v
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hO.aestronglyMeasurable, gib_lin v hO.ennreal_ofReal, EP, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, div_eq_inv_mul]
  congr 2
  exact lintegral_congr fun u => mul_comm _ _

lemma Un.mono {v : VB m.s} {η : ℝ} {mw : ℕ} {h : HΔ m.s} {K K' : ℝ} (U : Un m v η mw h K) (hK : K ≤ K') (hρ : (0 : ℝ) ≤ m.s.ρ₀) : Un m v η mw h K' where
  K2 := U.K2.trans hK
  sm := U.sm
  M := U.M
  hN := U.hN
  hR := U.hR
  hℓ := U.hℓ.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  hCr := fun J hJ => (U.hCr J hJ).trans (mul_le_mul_of_nonneg_right hK (by positivity))
  hCl := U.hCl.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  hKs := U.hKs.trans hK
  hCbg := U.hCbg.trans hK
  hlam := U.hlam.trans hK
  hnw := U.hnw.trans hK
  hg1 := U.hg1.trans hK
  hg2 := U.hg2.trans hK
  hc0 := U.hc0.trans hK
  hL := U.hL.trans hK
  hCd := U.hCd.trans hK
  hCn := U.hCn.trans hK
  hη := U.hη.trans hK
  hθ := by
    have h0 := U.K2
    have h1 : 1 / K' ≤ 1 / K := one_div_le_one_div_of_le (by linarith) hK
    linarith [U.hθ]

end

end Md

/-- 引理 15.7 所需的附加前提：附录 B 的估计与数值条件。 -/
structure InsD {s : SD} (v : VB s) where
  lam : ℝ
  K₀ : ℝ
  θ : ℝ
  Cp : ℝ
  τ : ℝ
  ν : ℝ
  estT : v.B.EstT lam K₀
  si : Bulk.SmallIns s.L v.R lam K₀ v.M₁ v.β θ Cp τ ν

section

variable {s : SD} {v : VB s} {f : E3 → ℝ} {R : ℕ}

lemma ZO_nonneg {B : Bulk (fld v.P s.L s.odd)} {Om : ℕ → Finset Pos} {V0 : Blk → Sm → ℝ} {𝒪 : Sm → ℝ} (h : ∀ φ, 0 ≤ 𝒪 φ) : ∀ j Φ, 0 ≤ B.ZO Om V0 𝒪 j Φ
  | 0, φ => mul_nonneg (h φ) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  | j + 1, φ => integral_nonneg fun _ => ZO_nonneg h j _

/-- 引理 15.7 用于三角函数。 -/
theorem InsD.insP (I : InsD v) (T : Tst f R) (c : ℝ) : ∃ cinf C : ℝ, ∀ (g : Gm s) (w : V0d v g), InsP w.vb (Oc f c) (Bxk R) cinf C I.θ := by
  obtain ⟨c₀, -, h2⟩ := Bulk.lemma_15_7 v.fl v.est I.estT v.R2 v.sm I.si v.se cO_pos (Bxk_conn s.L R) (T.bd c)
  have h1 := I.si.θ_lt; have h3 := I.si.θ_pos; have h4 := I.si.Cp_ge; have h5 := v.se.M1
  have hC : 0 ≤ Bulk.C157 I.Cp I.θ v.M₁ (cO v f R) (Bxk R) := by
    have : 0 < 1 - I.θ := by linarith
    have : 0 < cO v f R := cO_pos
    unfold Bulk.C157 Bulk.n0; positivity
  refine ⟨max c₀ 0, _, fun g w => ⟨le_max_right _ _, hC, h3.le, fun Om V0 hD j K hj hK h Φ hΦ => ?_⟩⟩
  obtain ⟨a1, a2⟩ := h2 Om V0 hD j K hj hK h Φ hΦ
  refine ⟨a1, le_trans ?_ a2⟩
  have a3 : 0 ≤ v.B.ZO Om V0 (Oc f c) j Φ / v.B.Zi Om V0 j Φ := div_nonneg (ZO_nonneg (Oc0 c) j Φ) a1.le
  have e := abs_max_sub_max_le_abs (v.B.ZO Om V0 (Oc f c) j Φ / v.B.Zi Om V0 j Φ) c₀ 0
  rw [max_eq_left a3] at e
  exact e

/-- **定理 F（特征泛函）。** 参数固定，区域 `ρ₀ → ∞` 时，截断的临界测度的特征泛函收敛，极限只依赖体的流与 `f`，
与区域的取法、单位块上的势能 `V0` 在 `|x| > ρ₀/2` 处的取法都无关。 -/
theorem theorem_F_char (h : HΔ s) (S : SM v) {η : ℝ} {mw : ℕ} (M : SMw v η mw) (hN : 2 ≤ s.N) (I : InsD v) (T : Tst f R) :
    ∃ c : ℂ, ∀ (cM cu : ℝ), 0 ≤ cu → ∀ (g : ℕ → Gm s) (w : ∀ n, V0d v (g n)), (∀ n, GmB (g n) (w n) cM cu) → (∀ n, ((g n).ρ₀ : ℝ) ^ (0.76 : ℝ) < (s.L : ℝ) ^ ((g n).J + 1)) →
      Tendsto (fun n => ((g n).ρ₀ : ℝ)) atTop atTop →
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (ell f φ : ℂ)) ∂(Md.gib (w n).vb)) atTop (𝓝 c) := by
  obtain ⟨c₁, C₁, h1⟩ := I.insP T 0
  obtain ⟨c₂, C₂, h2⟩ := I.insP T (-(Real.pi / 2))
  refine ⟨((2 * c₁ - 1 : ℝ) : ℂ) + ((2 * c₂ - 1 : ℝ) : ℂ) * Complex.I, fun cM cu hcu g w hB hJ hρ => ?_⟩
  obtain ⟨K, hK2, hK⟩ := fam_Un h S M hN cM hcu
  have key : ∀ (c cinf C : ℝ), (∀ (g : Gm s) (w : V0d v g), InsP w.vb (Oc f c) (Bxk R) cinf C I.θ) → Tendsto (fun n => ∫ φ, Oc f c φ ∂(Md.gib (w n).vb)) atTop (𝓝 cinf) := by
    intro c cinf C hI
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK' : 2 ≤ max K cinf := hK2.trans (le_max_left _ _)
    obtain ⟨K', hK2', hKK, hcK⟩ : ∃ K' : ℝ, 2 ≤ K' ∧ K ≤ K' ∧ cinf ≤ K' := ⟨_, hK', le_max_left _ _, le_max_right _ _⟩
    obtain ⟨X₀, hX₀⟩ := Md.theorem_F hK2' (C := C) I.si.θ_pos.le I.si.θ_lt R (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hρ.eventually_ge_atTop X₀).and (hρ.eventually_ge_atTop 0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨n1, n2⟩ := hN n hn
    obtain ⟨k1, k2⟩ := hK (g n) (w n) (hB n)
    rw [Md.gib_EP _ (T.Oc_meas c) (Oc0 c), Real.dist_eq]
    refine lt_of_le_of_lt (hX₀ (g n).md (w n).vb η mw (re_HΔ h (g n)) (k1.mono hKK n2) (k2.trans hKK) n1 (hJ n) (Oc f c) (Bxk R) cinf 0 (T.Oc_meas c) (Oc0 c) (Oc1 c) (hI _ _) hcK
      (mem_Bxk.2 ⟨rfl, fun k => by simp⟩) (fun x hx => ⟨(mem_Bxk.1 hx).1, fun i => by simpa using (mem_Bxk.1 hx).2 i⟩) (fun i => ?_)) (half_lt_self hε)
    have : (0 : ℝ) ≤ (g n).ρ₀ := n2
    show 16 * |(0 : ℤ)| ≤ (g n).ρ₀
    rw [abs_zero, mul_zero]; exact_mod_cast this
  have t1 := key 0 c₁ C₁ h1
  have t2 := key (-(Real.pi / 2)) c₂ C₂ h2
  have e : ∀ n, ∫ φ, Complex.exp (Complex.I * (ell f φ : ℂ)) ∂(Md.gib (w n).vb) =
      ((2 * (∫ φ, Oc f 0 φ ∂(Md.gib (w n).vb)) - 1 : ℝ) : ℂ) + ((2 * (∫ φ, Oc f (-(Real.pi / 2)) φ ∂(Md.gib (w n).vb)) - 1 : ℝ) : ℂ) * Complex.I := fun n => by
    set μ := Md.gib (w n).vb
    have i1 : ∀ c, Integrable (Oc f c) μ := fun c => Integrable.of_bound (T.Oc_meas c).aestronglyMeasurable 1 (ae_of_all _ fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (Oc0 c φ)]; exact Oc1 c φ)
    have e1 : ∀ c, 2 * (∫ φ, Oc f c φ ∂μ) - 1 = ∫ φ, Real.cos (ell f φ + c) ∂μ := fun c => by
      rw [← integral_const_mul, show (1 : ℝ) = ∫ _φ : Sm, (1 : ℝ) ∂μ by simp, ← integral_sub ((i1 c).const_mul 2) (integrable_const _)]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      simp only [Oc, integral_const, probReal_univ, smul_eq_mul, mul_one]; ring
    have m1 : ∀ c, Integrable (fun φ => ((Real.cos (ell f φ + c) : ℝ) : ℂ)) μ := fun c =>
      (Integrable.of_bound ((Real.measurable_cos.comp (T.meas.add_const c)).aestronglyMeasurable) 1 (ae_of_all _ fun φ => Real.abs_cos_le_one _)).ofReal
    rw [e1, e1, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add (m1 0) ((m1 _).mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [add_zero]
    rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two, mul_comm, Complex.exp_mul_I]
    push_cast; rfl
  simp only [e]
  refine Tendsto.add ?_ (Tendsto.mul_const _ ?_)
  · exact (Complex.continuous_ofReal.tendsto _).comp ((t1.const_mul 2).sub_const 1)
  · exact (Complex.continuous_ofReal.tendsto _).comp ((t2.const_mul 2).sub_const 1)

end

end FC

end Flow

end ConformalPhi4
