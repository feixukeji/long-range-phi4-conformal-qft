/-
引理 15.12，近处：`∫ g φ` 的二阶矩由 `V` 控制（对固定的最粗的场）。
-/
import ConformalPhi4.NearD

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {g : Sm} {x₀ : E3} {d Cg : ℝ} {W : ((s.alg b).C → Yc) → ℝ≥0∞}

/-- 总的场。 -/
noncomputable def Tot (b : Sm) (σ : (s.alg b).C → Yc) : Sm := b + ∑ c, s.D.Ic s.L c.1 (σ c).1

lemma Tot_split (hg : Cs g) (σ : (s.alg b).C → Yc) : ∫ x, (g : E3 → ℝ) x * (Tot b σ : E3 → ℝ) x = (∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x) + Yu b g σ := by
  have e : Tot b σ = Ph b (K0 s) σ + ∑ c ∈ (Ef (St b (K0 s)) σ)ᶜ, s.D.Ic s.L c.1 (σ c).1 := by
    show b + ∑ c, s.D.Ic s.L c.1 (σ c).1 = (b + ∑ c ∈ Ef (St b (K0 s)) σ, s.D.Ic s.L c.1 (σ c).1) + _
    rw [← Finset.sum_add_sum_compl (Ef (St b (K0 s)) σ), add_assoc]
  rw [Yu, YA, e]
  generalize Ph b (K0 s) σ = f1
  generalize ∑ c ∈ (Ef (St b (K0 s)) σ)ᶜ, s.D.Ic s.L c.1 (σ c).1 = f2
  rw [← integral_add (gYi hg f1) (gYi hg f2)]
  exact integral_congr_ae (ae_of_all _ fun x => mul_add _ _ _)

/-- `Eσ` 的可积的上界。 -/
noncomputable def EA (b : Sm) (x₀ : E3) (d : ℝ) (σ : (s.alg b).C → Yc) : ℝ :=
  6 * ∑ a ∈ An s x₀ d, vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) * (tt b (K0 s) (InR s.L (zJ s a) (s.L ^ s.J)) σ + ee b (K0 s) (InR s.L (zJ s a) (s.L ^ s.J)) σ)

lemma EA_nonneg (σ : (s.alg b).C → Yc) : 0 ≤ EA b x₀ d σ := (Eσ_nonneg σ).trans (Eσ_le σ)

/-- 区域的条件。 -/
def Hout (s : SD) (x₀ : E3) (d : ℝ) (ρ : ℕ) : Prop := ∀ a ∈ An s x₀ d, ∀ k, 2 * (|zJ s a k| + ρ + 1) ≤ s.ρ₀

lemma EA_i (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) (ho : Hout s x₀ d (s.L ^ s.J)) : Integrable (EA b x₀ d) (νW b W) :=
  (integrable_finsetSum _ fun a ha => ((tt_ν hW _).add (ee_i hW hle S (fun k => ho a ha k) (K0 s))).const_mul _).const_mul _

/-- `ρ₁ = 2L^{J+1}`。 -/
def r1 (s : SD) : ℕ := 2 * s.L ^ (s.J + 1)

lemma r1_ge : s.L ^ s.J + s.L ^ (s.J + 1) ≤ r1 s := by
  have : s.L ^ s.J ≤ s.L ^ (s.J + 1) := Nat.pow_le_pow_right s.odd.pos (by omega)
  unfold r1; omega

/-- 附近的 `V` 的加权和。 -/
noncomputable def Vn (v : VB s) (b : Sm) (W : ((s.alg b).C → Yc) → ℝ≥0∞) (x₀ : E3) (d : ℝ) : ℝ :=
  6 * ∑ a ∈ An s x₀ d, vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) * (((s.L : ℝ) ^ 6 + 2 / v.g₀) * Vq v b W (zJ s a) (r1 s) + nJ s (r1 s) * Z0 b W)

lemma EA_E (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v) (ho : Hout s x₀ d (r1 s)) : ∫ σ, EA b x₀ d σ ∂(νW b W) ≤ Vn v b W x₀ d := by
  have hg := v.g0
  have hr := r1_ge (s := s)
  have ho' : ∀ a ∈ An s x₀ d, ∀ k, 2 * (|zJ s a k| + (s.L ^ s.J : ℕ) + 1) ≤ s.ρ₀ := fun a ha k => by
    have := ho a ha k
    have h2 : ((s.L ^ s.J : ℕ) : ℤ) ≤ (r1 s : ℤ) := by exact_mod_cast (show s.L ^ s.J ≤ r1 s by omega)
    linarith
  have hi : ∀ a ∈ An s x₀ d, Integrable (fun σ => vp (tJ s) x₀ (ct s.L ⟨s.J, a⟩) * (tt b (K0 s) (InR s.L (zJ s a) (s.L ^ s.J)) σ + ee b (K0 s) (InR s.L (zJ s a) (s.L ^ s.J)) σ)) (νW b W) := fun a ha =>
    ((tt_ν hW _).add (ee_i hW hle S (ho' a ha) (K0 s))).const_mul _
  unfold EA Vn
  rw [integral_const_mul, integral_finsetSum _ hi]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (by norm_num)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (vp_pos tJ_pos _ _).le
  rw [integral_add (tt_ν hW _) (ee_i hW hle S (ho' a ha) (K0 s))]
  have h1 := tt_E (b := b) hW (z := zJ s a) hr
  have h2 : eE b W (zJ s a) (s.L ^ s.J) ≤ eE b W (zJ s a) (r1 s) := eE_mono hW hle S (ho a ha) (by omega)
  have h3 : xE b W (zJ s a) (r1 s) ≤ Vq v b W (zJ s a) (r1 s) := by
    rw [Vq_eq]; have := aE_nonneg (b := b) (W := W) (z := zJ s a) (ρ := r1 s); have := eE_nonneg (b := b) (W := W) (z := zJ s a) (ρ := r1 s)
    have : 0 ≤ v.g₀ / 2 * eE b W (zJ s a) (r1 s) := by positivity
    linarith
  have h4 : v.g₀ / 2 * eE b W (zJ s a) (r1 s) ≤ Vq v b W (zJ s a) (r1 s) := by
    rw [Vq_eq]; have := aE_nonneg (b := b) (W := W) (z := zJ s a) (ρ := r1 s); have := xE_nonneg (b := b) (W := W) (z := zJ s a) (ρ := r1 s)
    linarith
  have h5 : eE b W (zJ s a) (r1 s) ≤ 2 / v.g₀ * Vq v b W (zJ s a) (r1 s) := by
    calc _ = 2 / v.g₀ * (v.g₀ / 2 * eE b W (zJ s a) (r1 s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : (s.L : ℝ) ^ 6 * xE b W (zJ s a) (r1 s) ≤ (s.L : ℝ) ^ 6 * Vq v b W (zJ s a) (r1 s) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h7 : ∫ σ, ee b (K0 s) (InR s.L (zJ s a) (s.L ^ s.J)) σ ∂(νW b W) = eE b W (zJ s a) (s.L ^ s.J) := rfl
  rw [h7]
  linarith

/-- 常数。 -/
noncomputable def Bκ (v : VB s) (Cg : ℝ) : ℝ := 80 * Cg ^ 2 * (1 + I4) + 24 * I4 * (cU v * (40 * cSm s * Cg)) ^ 2

noncomputable def Aκ (v : VB s) (Cg κ K : ℝ) : ℝ := 2 * Cg ^ 2 * (1 + I4) ^ 2 / κ + 144 * I4 ^ 2 * (cU v * (40 * cSm s * Cg)) ^ 2 / κ + 4 * K ^ 2

lemma aQ_le (hC : 0 < Cg) (h1 : 40 * cSm s * Cg ≤ 1) (hΔ : 4 * s.D.Δ ≤ 3) {Q : Blk} (hQ : Q ∈ s.Cl) : aQ s (GT s x₀ d Cg) Q ≤ 1 := by
  have ht := tJ_pos (s := s); have hcS := cSm_nonneg (s := s)
  have hq : (0 : ℝ) < (s.L : ℝ) ^ Q.lev := by have := s.L0; positivity
  have hl := lev_tJ (s := s) (s.mem_Cl.1 hQ).1
  have h2 : GT s x₀ d Cg Q ≤ 40 * Cg * tJ s ^ (s.D.Δ - 3) := by
    unfold GT; split_ifs
    · have := vp_le ht x₀ (ct s.L Q : E3)
      calc _ ≤ 40 * Cg * tJ s ^ (s.D.Δ - 3) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
    · positivity
  have h3 : ((s.L : ℝ) ^ Q.lev) ^ (3 - s.D.Δ) ≤ tJ s ^ (3 - s.D.Δ) := Real.rpow_le_rpow hq.le hl (by linarith)
  calc aQ s (GT s x₀ d Cg) Q ≤ cSm s * (40 * Cg * tJ s ^ (s.D.Δ - 3)) * tJ s ^ (3 - s.D.Δ) := by unfold aQ; gcongr
    _ = 40 * cSm s * Cg * (tJ s ^ (s.D.Δ - 3) * tJ s ^ (3 - s.D.Δ)) := by ring
    _ = 40 * cSm s * Cg := by rw [← Real.rpow_add ht, show s.D.Δ - 3 + (3 - s.D.Δ) = 0 by ring, Real.rpow_zero, mul_one]
    _ ≤ 1 := h1

/-- **近处的二阶矩**（引理 15.12，对固定的最粗的场）。 -/
theorem near_sq (T : TF s g x₀ d Cg) (hreg : ∀ y : E3, ‖y - x₀‖ ≤ d → ∀ k, |y k| ≤ s.M) (hΔ : 4 * s.D.Δ ≤ 3) (hC : 40 * cSm s * Cg ≤ 1) (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ) (S : SM v)
    (hN : 2 ≤ s.N) (ho : Hout s x₀ d (r1 s)) {κ : ℝ} (hκ : 0 < κ) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ σ, ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (Tot b σ : E3 → ℝ) x) ^ 2) * W σ ∂(μC b) ≤
      ENNReal.ofReal (Aκ v Cg κ K * Z0 b W + κ * Bκ v Cg * Vn v b W x₀ d) + ENNReal.ofReal (64 * Real.exp (-K / 2) * Real.exp (‖s.D.Fs T.cs‖ ^ 2 / 2)) * ∫⁻ σ, v.W0 b σ ∂(μC b) := by
  have hI := I4_nonneg
  have hr := r1_ge (s := s)
  have := νW_fin b hW
  have ho' : Hout s x₀ d (s.L ^ s.J) := fun a ha k => by
    have := ho a ha k
    have h2 : ((s.L ^ s.J : ℕ) : ℤ) ≤ (r1 s : ℤ) := by exact_mod_cast (show s.L ^ s.J ≤ r1 s by omega)
    linarith
  have hYs := Yu_sq (v := v) (b := b) T.cs S hN T.GQ' (fun Q hQ _ => aQ_le T.C0 hC hΔ hQ) hW hle hK
  set G := GT s x₀ d Cg with hG
  have hUm := Ut_meas (v := v) (b := b) G
  have hYm := Yu_meas (s := s) (b := b) (g := g)
  have hWm := hW.meas
  -- 逐点
  have h1 : ∀ σ, 2 * (∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x) ^ 2 + 2 * (2 * Ut v b G σ ^ 2 + 2 * K ^ 2) ≤ Aκ v Cg κ K + κ * Bκ v Cg * EA b x₀ d σ := fun σ => by
    have a1 := rev_sq (σ := σ) (S := St b (K0 s)) T hreg hΔ hκ (Ph b (K0 s) σ)
    have a2 := Ut_sq (x₀ := x₀) (d := d) hΔ T.C0 hκ S σ
    have a3 := Eσ_le (x₀ := x₀) (d := d) σ
    set F := (fin' (St b (K0 s)) σ).filter (nr s x₀ d)
    have hv : ∀ Q, 0 ≤ vp (tJ s) x₀ (ct s.L Q) := fun Q => (vp_pos tJ_pos _ _).le
    have a4 : ∑ Q ∈ F, vp (tJ s) x₀ (ct s.L Q) * en s.D.Δ s.L (Ph b (K0 s) σ) Q ≤ EA b x₀ d σ := le_trans (Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (by linarith) (hv Q)) a3
    have a5 : ∑ Q ∈ F, vp (tJ s) x₀ (ct s.L Q) ≤ EA b x₀ d σ := le_trans (Finset.sum_le_sum fun Q _ => by
      have := en_nonneg (Δ := s.D.Δ) (L := s.L) (Ph b (K0 s) σ) Q
      nlinarith [hv Q]) a3
    have a6 := mul_le_mul_of_nonneg_left a4 (by have := T.C0; positivity : 0 ≤ 40 * κ * Cg ^ 2 * (1 + I4))
    have a7 := mul_le_mul_of_nonneg_left a5 (by positivity : 0 ≤ (cU v * (40 * cSm s * Cg)) ^ 2 * (6 * I4) * κ)
    have e1 : (cU v * (40 * cSm s * Cg)) ^ 2 * (6 * I4) * (κ * ∑ Q ∈ F, vp (tJ s) x₀ (ct s.L Q) + 6 * I4 / κ) =
      (cU v * (40 * cSm s * Cg)) ^ 2 * (6 * I4) * κ * ∑ Q ∈ F, vp (tJ s) x₀ (ct s.L Q) + 36 * I4 ^ 2 * (cU v * (40 * cSm s * Cg)) ^ 2 / κ := by ring
    have e2 : Aκ v Cg κ K + κ * Bκ v Cg * EA b x₀ d σ = 2 * (Cg ^ 2 * (1 + I4) ^ 2 / κ + 40 * κ * Cg ^ 2 * (1 + I4) * EA b x₀ d σ) +
        4 * ((cU v * (40 * cSm s * Cg)) ^ 2 * (6 * I4) * κ * EA b x₀ d σ + 36 * I4 ^ 2 * (cU v * (40 * cSm s * Cg)) ^ 2 / κ) + 4 * K ^ 2 := by unfold Aκ Bκ; ring
    rw [e2]; rw [e1] at a2
    linarith
  have hPm : Measurable fun σ : (s.alg b).C → Yc => ∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x := by
    have h2 : Measurable fun q : ((s.alg b).C → Yc) × E3 => (g : E3 → ℝ) q.2 * (Ph b (K0 s) q.1 : E3 → ℝ) q.2 :=
      ((sm_m g).comp measurable_snd).mul (joint_meas.comp (((Ph_meas b (K0 s)).comp measurable_fst).prodMk measurable_snd))
    exact h2.stronglyMeasurable.integral_prod_right'.measurable
  have m1 : Measurable fun σ => ENNReal.ofReal (2 * (∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x) ^ 2) * W σ := ((hPm.pow_const 2).const_mul 2).ennreal_ofReal.mul hWm
  have m2 : Measurable fun σ => ENNReal.ofReal (2 * (2 * Ut v b G σ ^ 2 + 2 * K ^ 2)) * W σ := ((((hUm.pow_const 2).const_mul 2).add_const _).const_mul 2).ennreal_ofReal.mul hWm
  calc ∫⁻ σ, ENNReal.ofReal ((∫ x, (g : E3 → ℝ) x * (Tot b σ : E3 → ℝ) x) ^ 2) * W σ ∂(μC b)
      ≤ ∫⁻ σ, (ENNReal.ofReal (2 * (∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x) ^ 2) * W σ + ENNReal.ofReal 2 * (ENNReal.ofReal (Yu b g σ ^ 2) * W σ)) ∂(μC b) := lintegral_mono fun σ => by
        show _ ≤ ENNReal.ofReal (2 * (∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x) ^ 2) * W σ + ENNReal.ofReal 2 * (ENNReal.ofReal (Yu b g σ ^ 2) * W σ)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [Tot_split T.cs σ]
        generalize ∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x = p
        generalize Yu b g σ = q
        nlinarith [sq_nonneg (p - q)]
    _ ≤ ∫⁻ σ, ENNReal.ofReal (2 * (∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x) ^ 2) * W σ ∂(μC b) + ENNReal.ofReal 2 * (∫⁻ σ, ENNReal.ofReal (2 * Ut v b G σ ^ 2 + 2 * K ^ 2) * W σ ∂(μC b) +
        ENNReal.ofReal (32 * Real.exp (-K / 2) * Real.exp (‖s.D.Fs T.cs‖ ^ 2 / 2)) * ∫⁻ σ, v.W0 b σ ∂(μC b)) := by
        rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact add_le_add le_rfl (mul_le_mul_right hYs _)
    _ = ∫⁻ σ, ENNReal.ofReal (2 * (∫ x, (g : E3 → ℝ) x * (Ph b (K0 s) σ : E3 → ℝ) x) ^ 2 + 2 * (2 * Ut v b G σ ^ 2 + 2 * K ^ 2)) * W σ ∂(μC b) +
        ENNReal.ofReal (64 * Real.exp (-K / 2) * Real.exp (‖s.D.Fs T.cs‖ ^ 2 / 2)) * ∫⁻ σ, v.W0 b σ ∂(μC b) := by
        rw [mul_add, ← add_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left m1]
        congr 1
        · refine lintegral_congr fun σ => ?_
          beta_reduce
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        · congr 2; ring
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        have h2 : ∫⁻ σ, ENNReal.ofReal (Aκ v Cg κ K + κ * Bκ v Cg * EA b x₀ d σ) * W σ ∂(μC b) = ENNReal.ofReal (∫ σ, (Aκ v Cg κ K + κ * Bκ v Cg * EA b x₀ d σ) ∂(νW b W)) := by
          have hB : 0 ≤ Bκ v Cg := by unfold Bκ; positivity
          have hA : 0 ≤ Aκ v Cg κ K := by unfold Aκ; positivity
          have hi : Integrable (fun σ => Aκ v Cg κ K + κ * Bκ v Cg * EA b x₀ d σ) (νW b W) := (integrable_const _).add ((EA_i hW hle S ho').const_mul _)
          rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun σ => add_nonneg hA (mul_nonneg (by positivity) (EA_nonneg σ)))]
          rw [lintegral_withDensity_eq_lintegral_mul₀' hWm.aemeasurable (by
            exact (hi.1.aemeasurable.ennreal_ofReal))]
          exact lintegral_congr fun σ => mul_comm _ _
        refine (lintegral_mono fun σ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (h1 σ)) _).trans (h2.trans_le (ENNReal.ofReal_le_ofReal ?_))
        have hB : 0 ≤ Bκ v Cg := by unfold Bκ; positivity
        rw [integral_add (integrable_const _) ((EA_i hW hle S ho').const_mul _), const_ν, integral_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (EA_E hW hle S ho) (by positivity))

end

end FC

end Flow

end ConformalPhi4
