/-
引理 14.3：同一个裸测度的不自治的流 `u_{k+1} = f_{(k)}(u_k)`（第 `k` 步用 `Γ_k`、`C_k`）。

(a) 临界值 `μ⁽⁰⁾` 存在唯一，`|μ_k| ≤ C_L ε²`，加权的 `g̃_k` 分量 `≤ 1/16`；
(b) 它与 `u` 的流的任一条临界轨道之差趋于零。
前提 `BK` 是引理 14.2(a) 的内容：[2] 的估计对每个 `f_{(k)}` 成立，`g̃` 的方程多一项 `C_L ε² L^{-2k}`。
(b) 另用引理 14.2(b)：沿轨道 `‖f_{(k)}(u_k) - f(u_k)‖ ≤ C L^{-2k}`。
-/
import ConformalPhi4.NonAuto
import ConformalPhi4.Lemma81

open Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace BMS

open CriticalOrbit NonAuto

variable {𝓡 𝓦 : Type*} [NormedAddCommGroup 𝓡] [NormedSpace ℝ 𝓡] [NormedAddCommGroup 𝓦]
  [NormedSpace ℝ 𝓦]

/-- 引理 14.2(a)：每个 `f_{(k)}` 满足的界，常数对 `k` 一致。 -/
structure BK (F : ℕ → FlowMap 𝓡 𝓦) (L ε K₀ CL cw : ℝ) : Prop where
  θ_eq : ∀ k, (F k).θ = 2 - L ^ ε
  lam_eq : ∀ k, (F k).lam = L ^ ((3 + ε) / 2)
  cw_pos : 0 < cw
  CL_nonneg : 0 ≤ CL
  xi_bd : ∀ k u, boxNorm ε cw u ≤ 1 →
    |(F k).xi u| ≤ K₀ * ε ^ (11 / 4 - 1 / 64 : ℝ) + CL * ε ^ (2 : ℝ) * (L ^ (2 * k))⁻¹
  rho_bd : ∀ k u, boxNorm ε cw u ≤ 1 → |(F k).rho u| ≤ CL * ε ^ (2 : ℝ)
  U_bd : ∀ k u, boxNorm ε cw u ≤ 1 → ‖(F k).U u‖ ≤ L ^ (-(1 / 4) : ℝ) * ε ^ (11 / 4 - 1 / 64 : ℝ)
  w_bd : ∀ k w, ‖w‖ ≤ cw → ‖(F k).v0 + (F k).lin w‖ ≤ cw * (1 / 4)
  lin_bd : ∀ k w, ‖(F k).lin w‖ ≤ L ^ (-(1 / 4) : ℝ) * ‖w‖
  xi_lip : ∀ k u u', boxNorm ε cw u ≤ 1 / 4 → boxNorm ε cw u' ≤ 1 / 4 →
    |(F k).xi u - (F k).xi u'| ≤ (K₀ * ε ^ (11 / 4 - 1 / 64 : ℝ) + CL * ε ^ (5 / 2 : ℝ)) * boxNorm ε cw (u - u')
  rho_lip : ∀ k u u', boxNorm ε cw u ≤ 1 / 4 → boxNorm ε cw u' ≤ 1 / 4 →
    |(F k).rho u - (F k).rho u'| ≤ CL * ε ^ (5 / 2 : ℝ) * boxNorm ε cw (u - u')
  U_lip : ∀ k u u', boxNorm ε cw u ≤ 1 / 4 → boxNorm ε cw u' ≤ 1 / 4 →
    ‖(F k).U u - (F k).U u'‖ ≤ 4 * L ^ (-(1 / 4) : ℝ) * ε ^ (11 / 4 - 1 / 64 : ℝ) * boxNorm ε cw (u - u')

/-- `ε` 充分小。 -/
structure SmallK (L ε K₀ CL : ℝ) : Prop where
  sm : Small L ε K₀ CL
  t1 : 4 * K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) ≤ 1
  t2 : 64 * CL * ε ^ (1 / 2 : ℝ) ≤ 1

theorem exists_smallK (L K₀ CL : ℝ) (hL : 1 ≤ L) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → SmallK L ε K₀ CL := by
  have hp : ∀ (C p : ℝ), 0 < p → ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε ^ p ≤ 1 := by
    intro C p hp
    have h1 : Tendsto (fun ε : ℝ => C * ε ^ p) (𝓝[>] 0) (𝓝 (C * 0 ^ p)) :=
      ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul C
    rw [Real.zero_rpow hp.ne', mul_zero] at h1
    exact h1.eventually_le_const one_pos
  obtain ⟨ε₁, h1, hs⟩ := exists_small L K₀ CL hL
  obtain ⟨ε₂, h2, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hp (4 * K₀) (1 / 4 - 1 / 64) (by norm_num)).and (hp (64 * CL) (1 / 2) (by norm_num)))
  refine ⟨min ε₁ ε₂, lt_min h1 h2, fun ε h0 hε => ?_⟩
  obtain ⟨a, b⟩ := hsub ⟨h0, hε.trans (min_le_right _ _)⟩
  exact ⟨hs ε h0 (hε.trans (min_le_left _ _)), a, b⟩

lemma one_add_le_rpow {L ε : ℝ} (hL : (65536 : ℝ) ≤ L) : 1 + 8 * ε ≤ L ^ ε ∨ ε < 0 := by
  rcases lt_or_ge ε 0 with h | hε
  · exact Or.inr h
  left
  have hL0 : 0 < L := by linarith
  have hlog : 8 ≤ Real.log L := by
    have h1 : Real.log (65536 : ℝ) ≤ Real.log L := Real.log_le_log (by norm_num) hL
    have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h3
    linarith
  rw [Real.rpow_def_of_pos hL0]
  have := Real.add_one_le_exp (Real.log L * ε)
  nlinarith

lemma rpow_quarter {L : ℝ} (hL : (65536 : ℝ) ≤ L) : L ^ (-(1 / 4) : ℝ) ≤ 1 / 16 := by
  have h1 : L ^ (-(1 / 4) : ℝ) ≤ (65536 : ℝ) ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hL (by norm_num)
  have h2 : (65536 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / 16 := by
    rw [show (65536 : ℝ) = 16 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  linarith

section

variable {a b d c : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
include ha hb hd hc

lemma nrm_toState' (z : ℝ × (ℝ × 𝓡 × 𝓦)) : nrm a b d c (toState a b d c z) = ‖z‖ := by
  rw [← norm_ofState hd hc, ofState_toState ha.ne' hb.ne' hd.ne' hc.ne']

lemma toState_step' (F : FlowMap 𝓡 𝓦) (z : ℝ × (ℝ × 𝓡 × 𝓦)) :
    toState a b d c (CriticalOrbit.step F.lam (rho' F a b d c) (U' F a b d c) z) = F.f (toState a b d c z) := by
  simp only [toState, CriticalOrbit.step, FlowMap.f, rho', U', smul_smul, mul_inv_cancel₀ hd.ne',
    mul_inv_cancel₀ hc.ne', one_smul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show a * (F.θ * z.2.1 + _ / a) = F.θ * (a * z.2.1) + _
    field_simp
  · show b * (F.lam * z.1 + _ / b) = F.lam * (b * z.1) + _
    field_simp

lemma mem_box' (z : ℝ × (ℝ × 𝓡 × 𝓦)) :
    z ∈ CriticalOrbit.box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) ↔ nrm a b d c (toState a b d c z) ≤ 1 / 4 := by
  rw [nrm_toState' ha hb hd hc, Prod.norm_def, max_le_iff, Real.norm_eq_abs]; rfl

lemma toState_orb {F : ℕ → FlowMap 𝓡 𝓦} {lam : ℝ} (hlam : ∀ k, (F k).lam = lam) (z : ℝ × (ℝ × 𝓡 × 𝓦)) (k : ℕ) :
    toState a b d c (orb (fun k => step lam (rho' (F k) a b d c) (U' (F k) a b d c)) z k) =
      orb (fun k => (F k).f) (toState a b d c z) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orb, orb, ← ih, ← hlam k]
    exact toState_step' ha hb hd hc (F k) _

end

/-- 把 `g̃`、`R`、`𝐰` 三个分量分开的界。 -/
def SS (r : ℝ) : Set (ℝ × 𝓡 × 𝓦) := {v | |v.1| ≤ r ∧ ‖v.2.1‖ ≤ 1 / 4 ∧ ‖v.2.2‖ ≤ 1 / 4}

/-- `g̃` 分量的允许半径。 -/
noncomputable def rad (L ε CL : ℝ) (k : ℕ) : ℝ :=
  1 / 32 + CL * ε ^ (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, (L ^ (2 * j))⁻¹

lemma rad_le {L ε CL : ℝ} (hL : (65536 : ℝ) ≤ L) (hCL : 0 ≤ CL) (hε : 0 < ε) (h2 : 64 * CL * ε ^ (1 / 2 : ℝ) ≤ 1)
    (k : ℕ) : rad L ε CL k ≤ 1 / 16 := by
  have h1 : ∑ j ∈ Finset.range k, (L ^ (2 * j))⁻¹ ≤ 2 := by
    have h3 : ∀ j : ℕ, (L ^ (2 * j))⁻¹ ≤ (1 / 2 : ℝ) ^ j := fun j => by
      rw [one_div, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by nlinarith) j
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    have := Summable.sum_le_tsum (f := fun j : ℕ => (1 / 2 : ℝ) ^ j) (Finset.range k) (fun _ _ => by positivity)
      summable_geometric_two
    rwa [tsum_geometric_two] at this
  have h4 : 0 ≤ CL * ε ^ (1 / 2 : ℝ) := by positivity
  rw [rad]
  nlinarith

section main

variable {F : ℕ → FlowMap 𝓡 𝓦} {L ε K₀ CL cw : ℝ}

lemma rpow_eqs (hε : 0 < ε) (K₀ CL : ℝ) :
    K₀ * ε ^ (11 / 4 - 1 / 64 : ℝ) = ε ^ (3 / 2 : ℝ) * (K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) * ε) ∧
    CL * ε ^ (2 : ℝ) = ε ^ (3 / 2 : ℝ) * (CL * ε ^ (1 / 2 : ℝ)) ∧
    CL * ε ^ (5 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) * (CL * ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ)) ∧
    CL * ε ^ (2 : ℝ) = ε ^ (2 - 1 / 64 : ℝ) * (CL * ε ^ (1 / 64 : ℝ)) ∧
    CL * ε ^ (5 / 2 : ℝ) = ε ^ (2 - 1 / 64 : ℝ) * (CL * ε ^ (1 / 2 : ℝ) * ε ^ (1 / 64 : ℝ)) := by
  have e : ∀ p q : ℝ, ε ^ p * ε ^ q = ε ^ (p + q) := fun p q => (Real.rpow_add hε p q).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : ε ^ (3 / 2 : ℝ) * (K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) * ε) =
        K₀ * (ε ^ (3 / 2 : ℝ) * (ε ^ (1 / 4 - 1 / 64 : ℝ) * ε ^ (1 : ℝ))) := by rw [Real.rpow_one]; ring
    rw [this, e, e]; norm_num
  · rw [mul_left_comm, e]; norm_num
  · rw [mul_assoc, mul_left_comm, e, e]; norm_num
  · rw [mul_left_comm, e]; norm_num
  · rw [mul_assoc, mul_left_comm, e, e]; norm_num

/-- 归一化坐标中的 Lipschitz 界。 -/
theorem BK.lip (h : BK F L ε K₀ CL cw) (hL : (65536 : ℝ) ≤ L) (hs : SmallK L ε K₀ CL) :
    Lip (V := ℝ × 𝓡 × 𝓦) (L ^ ((3 + ε) / 2))
      (fun k => rho' (F k) (ε ^ (3 / 2 : ℝ)) (ε ^ (2 - 1 / 64 : ℝ)) (ε ^ (11 / 4 - 1 / 64 : ℝ)) cw)
      (fun k => U' (F k) (ε ^ (3 / 2 : ℝ)) (ε ^ (2 - 1 / 64 : ℝ)) (ε ^ (11 / 4 - 1 / 64 : ℝ)) cw)
      (1 / 4) (1 / 4) 1 2 := by
  have hε := hs.sm.pos
  have hc := h.cw_pos
  set a := ε ^ (3 / 2 : ℝ) with ha'
  set b := ε ^ (2 - 1 / 64 : ℝ) with hb'
  set d := ε ^ (11 / 4 - 1 / 64 : ℝ) with hd'
  have ha : 0 < a := Real.rpow_pos_of_pos hε _
  have hb : 0 < b := Real.rpow_pos_of_pos hε _
  have hd : 0 < d := Real.rpow_pos_of_pos hε _
  obtain ⟨e1, e2, e3, e4, e5⟩ := rpow_eqs hε K₀ CL
  have hLq := rpow_quarter hL
  have hLε := (one_add_le_rpow (ε := ε) hL).resolve_right (not_lt.2 hε.le)
  have hlam : L ≤ L ^ ((3 + ε) / 2) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hhalf := hs.sm.half
  have hp1 : ε ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hε.le (by linarith) (by norm_num)
  have hp2 : ε ^ (1 / 64 : ℝ) ≤ 1 := Real.rpow_le_one hε.le (by linarith) (by norm_num)
  have hq1 : 0 ≤ ε ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hε _).le
  have hq2 : 0 ≤ ε ^ (1 / 64 : ℝ) := (Real.rpow_pos_of_pos hε _).le
  have hCL := h.CL_nonneg
  have hs2 := hs.t2
  have hs1 := hs.t1
  have hθ : ∀ k, 0 ≤ (F k).θ := fun k => by rw [h.θ_eq]; linarith [hs.sm.s4]
  have hθ1 : ∀ k, (F k).θ ≤ 1 := fun k => by rw [h.θ_eq]; linarith
  have hN : ∀ z z' : ℝ × (ℝ × 𝓡 × 𝓦), boxNorm ε cw (toState a b d cw z - toState a b d cw z') = ‖z - z'‖ := fun z z' => by
    rw [← toState_sub]; exact nrm_toState' ha hb hd hc _
  refine ⟨by norm_num, by linarith, fun k z hz z' hz' => ?_, fun k z hz z' hz' => ?_⟩
  · have h1 : boxNorm ε cw (toState a b d cw z) ≤ 1 / 4 := (mem_box' ha hb hd hc z).1 hz
    have h2 : boxNorm ε cw (toState a b d cw z') ≤ 1 / 4 := (mem_box' ha hb hd hc z').1 hz'
    have hn : 0 ≤ ‖z - z'‖ := norm_nonneg _
    have hz1 : |z.2.1 - z'.2.1| ≤ ‖z - z'‖ := (norm_fst_le (z.2 - z'.2)).trans (norm_snd_le (z - z'))
    have hz2 : ‖z.2.2.2 - z'.2.2.2‖ ≤ ‖z - z'‖ :=
      (norm_snd_le (z.2.2 - z'.2.2)).trans ((norm_snd_le (z.2 - z'.2)).trans (norm_snd_le (z - z')))
    rw [U', U', Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · have h3 := h.xi_lip k _ _ h1 h2
      rw [hN, e1, e3, ← mul_add] at h3
      have h4 : |(F k).xi (toState a b d cw z) / a - (F k).xi (toState a b d cw z') / a| ≤ 1 * ‖z - z'‖ := by
        rw [← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha]
        refine h3.trans ?_
        have : K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) * ε + CL * ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) ≤ 1 := by nlinarith
        calc a * (K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) * ε + CL * ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ)) * ‖z - z'‖
            ≤ a * 1 * ‖z - z'‖ := by gcongr
          _ = _ := by ring
      have h5 : (F k).θ * z.2.1 + (F k).xi (toState a b d cw z) / a -
          ((F k).θ * z'.2.1 + (F k).xi (toState a b d cw z') / a) = (F k).θ * (z.2.1 - z'.2.1) +
            ((F k).xi (toState a b d cw z) / a - (F k).xi (toState a b d cw z') / a) := by ring
      simp only [Real.norm_eq_abs]
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (hθ k)]
      have h6 := mul_le_mul (hθ1 k) hz1 (abs_nonneg _) zero_le_one
      linarith
    · have h3 := h.U_lip k _ _ h1 h2
      rw [hN] at h3
      simp only
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, inv_mul_le_iff₀ hd]
      refine h3.trans ?_
      have h4 : 4 * L ^ (-(1 / 4) : ℝ) ≤ 2 := by linarith
      calc 4 * L ^ (-(1 / 4) : ℝ) * d * ‖z - z'‖ ≤ 2 * d * ‖z - z'‖ := by gcongr
        _ = _ := by ring
    · simp only
      rw [← smul_sub, add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, norm_smul, norm_inv,
        Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀ hc]
      refine (h.lin_bd k _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      have h7 : L ^ (-(1 / 4) : ℝ) * (cw * ‖z.2.2.2 - z'.2.2.2‖) ≤ 2 * (cw * ‖z - z'‖) := by
        have := norm_nonneg (z.2.2.2 - z'.2.2.2)
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hz2 hc.le) (by positivity) (by norm_num)
      linarith
  · have h1 : boxNorm ε cw (toState a b d cw z) ≤ 1 / 4 := (mem_box' ha hb hd hc z).1 hz
    have h2 : boxNorm ε cw (toState a b d cw z') ≤ 1 / 4 := (mem_box' ha hb hd hc z').1 hz'
    have hn : 0 ≤ ‖z - z'‖ := norm_nonneg _
    have h3 := h.rho_lip k _ _ h1 h2
    rw [hN, e5] at h3
    rw [rho', rho', ← sub_div, abs_div, abs_of_pos hb, div_le_iff₀ hb]
    refine h3.trans ?_
    have : CL * ε ^ (1 / 2 : ℝ) * ε ^ (1 / 64 : ℝ) ≤ 1 := by
      have h5 : CL * ε ^ (1 / 2 : ℝ) ≤ 1 := by linarith
      exact mul_le_one₀ h5 hq2 hp2
    calc b * (CL * ε ^ (1 / 2 : ℝ) * ε ^ (1 / 64 : ℝ)) * ‖z - z'‖ ≤ b * 1 * ‖z - z'‖ := by gcongr
      _ = _ := by ring

/-- 归一化坐标中存在性的前提。 -/
theorem BK.hyp (h : BK F L ε K₀ CL cw) (hL : (65536 : ℝ) ≤ L) (hs : SmallK L ε K₀ CL) :
    NonAuto.Hyp (V := ℝ × 𝓡 × 𝓦) (L ^ ((3 + ε) / 2))
      (fun k => rho' (F k) (ε ^ (3 / 2 : ℝ)) (ε ^ (2 - 1 / 64 : ℝ)) (ε ^ (11 / 4 - 1 / 64 : ℝ)) cw)
      (fun k => U' (F k) (ε ^ (3 / 2 : ℝ)) (ε ^ (2 - 1 / 64 : ℝ)) (ε ^ (11 / 4 - 1 / 64 : ℝ)) cw)
      (1 / 4) (fun k => SS (rad L ε CL k)) 1 := by
  have hε := hs.sm.pos
  have hc := h.cw_pos
  have hlip := h.lip hL hs
  have hCL := h.CL_nonneg
  have hsub : ∀ k, boxS (1 / 4) (SS (𝓡 := 𝓡) (𝓦 := 𝓦) (rad L ε CL k)) ⊆ box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) := by
    intro k z hz
    refine ⟨hz.1, ?_⟩
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (hz.2.1.trans ((rad_le hL hCL hε hs.t2 k).trans (by norm_num))) (max_le hz.2.2.1 hz.2.2.2)
  set a := ε ^ (3 / 2 : ℝ) with ha'
  set b := ε ^ (2 - 1 / 64 : ℝ) with hb'
  set d := ε ^ (11 / 4 - 1 / 64 : ℝ) with hd'
  have ha : 0 < a := Real.rpow_pos_of_pos hε _
  have hb : 0 < b := Real.rpow_pos_of_pos hε _
  have hd : 0 < d := Real.rpow_pos_of_pos hε _
  obtain ⟨e1, e2, e3, e4, e5⟩ := rpow_eqs hε K₀ CL
  have hLq := rpow_quarter hL
  have hLε := (one_add_le_rpow (ε := ε) hL).resolve_right (not_lt.2 hε.le)
  have hlam : L ≤ L ^ ((3 + ε) / 2) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine ⟨by norm_num, by positivity, by linarith, fun k z hz => ?_, fun k z hz => ?_, fun k => ?_, fun k => ?_⟩
  · have h1 : boxNorm ε cw (toState a b d cw z) ≤ 1 / 4 := (mem_box' ha hb hd hc z).1 (hsub k hz)
    have h2 := h.rho_bd k _ (h1.trans (by norm_num))
    rw [e4, ← hb'] at h2
    rw [rho', abs_div, abs_of_pos hb, div_le_iff₀ hb]
    have := mul_le_mul_of_nonneg_left hs.sm.s2 hb.le
    linarith
  · have h1 : boxNorm ε cw (toState a b d cw z) ≤ 1 / 4 := (mem_box' ha hb hd hc z).1 (hsub k hz)
    have h1' := h1.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
    refine ⟨?_, ?_, ?_⟩
    · have h2 := h.xi_bd k _ h1'
      have h3 : K₀ * d + CL * ε ^ (2 : ℝ) * (L ^ (2 * k))⁻¹ =
          a * (K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) * ε + CL * ε ^ (1 / 2 : ℝ) * (L ^ (2 * k))⁻¹) := by
        rw [e1, e2]; ring
      rw [h3] at h2
      have h4 : |(F k).xi (toState a b d cw z) / a| ≤
          K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) * ε + CL * ε ^ (1 / 2 : ℝ) * (L ^ (2 * k))⁻¹ := by
        rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith
      have hg : |z.2.1| ≤ rad L ε CL k := hz.2.1
      have hθ : 0 ≤ (F k).θ := by rw [h.θ_eq]; linarith [hs.sm.s4]
      have hr : 1 / 32 ≤ rad L ε CL k := by
        rw [rad]
        have : 0 ≤ CL * ε ^ (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, (L ^ (2 * j))⁻¹ :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
        linarith
      have hrs : rad L ε CL (k + 1) = rad L ε CL k + CL * ε ^ (1 / 2 : ℝ) * (L ^ (2 * k))⁻¹ := by
        rw [rad, rad, Finset.sum_range_succ]; ring
      show |(F k).θ * z.2.1 + (F k).xi (toState a b d cw z) / a| ≤ rad L ε CL (k + 1)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hθ, hrs]
      have h5 := mul_le_mul_of_nonneg_left hg hθ
      have h6 : (F k).θ * rad L ε CL k ≤ rad L ε CL k - ε / 4 := by
        rw [h.θ_eq]; nlinarith
      have h7 : K₀ * ε ^ (1 / 4 - 1 / 64 : ℝ) * ε ≤ ε / 4 := by nlinarith [hs.t1]
      linarith
    · show ‖d⁻¹ • (F k).U (toState a b d cw z)‖ ≤ 1 / 4
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, inv_mul_le_iff₀ hd]
      refine (h.U_bd k _ h1').trans ?_
      nlinarith
    · show ‖cw⁻¹ • ((F k).v0 + (F k).lin (cw • z.2.2.2))‖ ≤ 1 / 4
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀ hc]
      refine h.w_bd k _ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      have : ‖z.2.2.2‖ ≤ 1 / 4 := hz.2.2.2
      nlinarith
  · exact (continuousOn_of_lip (C := 1) fun z hz z' hz' => by
      rw [Real.norm_eq_abs]; exact hlip.rho_lip k z hz z' hz').mono (hsub k)
  · exact (continuousOn_of_lip (C := 2) fun z hz z' hz' => hlip.U_lip k z hz z' hz').mono (hsub k)

/-- **引理 14.3(a)**。 -/
theorem lemma_14_3_a (h : BK F L ε K₀ CL cw) (hL : (65536 : ℝ) ≤ L) (hs : SmallK L ε K₀ CL) {g₀ : ℝ}
    (hg : |g₀| ≤ 1 / 32 * ε ^ (3 / 2 : ℝ)) :
    ∃ μ₀ : ℝ, (∀ k, boxNorm ε cw (orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k) ≤ 1 / 4) ∧
      (∀ k, |(orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k).1| ≤ 1 / 16 * ε ^ (3 / 2 : ℝ)) ∧
      (∀ k, |(orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k).2.1| ≤ CL * ε ^ (2 : ℝ)) ∧
      ∀ μ', (∀ k, boxNorm ε cw (orb (fun k => (F k).f) (g₀, μ', 0, 0) k) ≤ 1 / 4) → μ' = μ₀ := by
  have hε := hs.sm.pos
  have hc := h.cw_pos
  have hCL := h.CL_nonneg
  have hlip := h.lip hL hs
  have hhyp := h.hyp hL hs
  have hrad := rad_le hL hCL hε hs.t2
  set a := ε ^ (3 / 2 : ℝ) with ha'
  set b := ε ^ (2 - 1 / 64 : ℝ) with hb'
  set d := ε ^ (11 / 4 - 1 / 64 : ℝ) with hd'
  have ha : 0 < a := Real.rpow_pos_of_pos hε _
  have hb : 0 < b := Real.rpow_pos_of_pos hε _
  have hd : 0 < d := Real.rpow_pos_of_pos hε _
  set v₀ : ℝ × 𝓡 × 𝓦 := (g₀ / a, 0, 0) with hv₀
  have hv : v₀ ∈ SS (𝓡 := 𝓡) (𝓦 := 𝓦) (rad L ε CL 0) := by
    refine ⟨?_, by simp [hv₀], by simp [hv₀]⟩
    show |g₀ / a| ≤ _
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, rad]
    simpa using hg
  have hto : ∀ m : ℝ, toState a b d cw (m, v₀) = (g₀, b * m, 0, 0) := by
    intro m
    simp only [toState, hv₀, smul_zero]
    rw [mul_div_cancel₀ _ ha.ne']
  obtain ⟨m, hm, horb⟩ := NonAuto.exists_critical hhyp hv
  set z := orb (fun k => step (L ^ ((3 + ε) / 2)) (rho' (F k) a b d cw) (U' (F k) a b d cw)) (m, v₀) with hz
  have hzo : ∀ k, toState a b d cw (z k) = orb (fun k => (F k).f) (g₀, b * m, 0, 0) k := fun k => by
    rw [hz, toState_orb ha hb hd hc h.lam_eq, hto]
  have hzb : ∀ k, z k ∈ box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) := fun k => by
    refine ⟨(horb k).1, ?_⟩
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le ((horb k).2.1.trans ((hrad k).trans (by norm_num))) (max_le (horb k).2.2.1 (horb k).2.2.2)
  have hN : ∀ k, boxNorm ε cw (orb (fun k => (F k).f) (g₀, b * m, 0, 0) k) ≤ 1 / 4 := fun k => by
    rw [← hzo]; exact (mem_box' ha hb hd hc (z k)).1 (hzb k)
  refine ⟨b * m, hN, fun k => ?_, ?_, fun μ' hμ' => ?_⟩
  · rw [← hzo]
    show |a * (z k).2.1| ≤ _
    rw [abs_mul, abs_of_pos ha]
    have : |(z k).2.1| ≤ 1 / 16 := (horb k).2.1.trans (hrad k)
    nlinarith
  · -- 从 `μ_k = λ⁻¹ (μ_{k+1} - ρ̃)` 反解
    set u := orb (fun k => (F k).f) (g₀, b * m, (0 : 𝓡), (0 : 𝓦)) with hu
    have hlam : 2 ≤ L ^ ((3 + ε) / 2) := by
      have : L ≤ L ^ ((3 + ε) / 2) := by
        calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hr : ∀ k, 2 * |(u k).2.1| ≤ |(u (k + 1)).2.1| + CL * ε ^ (2 : ℝ) := fun k => by
      have h1 : (u (k + 1)).2.1 = L ^ ((3 + ε) / 2) * (u k).2.1 + (F k).rho (u k) := by
        rw [← h.lam_eq k]; rfl
      have h2 := h.rho_bd k (u k) ((hN k).trans (by norm_num))
      have h3 : L ^ ((3 + ε) / 2) * (u k).2.1 = (u (k + 1)).2.1 - (F k).rho (u k) := by rw [h1]; ring
      have h4 : L ^ ((3 + ε) / 2) * |(u k).2.1| ≤ |(u (k + 1)).2.1| + |(F k).rho (u k)| := by
        have h5 : L ^ ((3 + ε) / 2) * |(u k).2.1| = |L ^ ((3 + ε) / 2) * (u k).2.1| := by
          rw [abs_mul, abs_of_pos (show 0 < L ^ ((3 + ε) / 2) by linarith)]
        rw [h5, h3]; exact abs_sub _ _
      have h6 := mul_le_mul_of_nonneg_right hlam (abs_nonneg (u k).2.1)
      linarith
    have hB : ∀ k, |(u k).2.1| ≤ b := fun k => by
      have h1 : |(u k).2.1 / b| ≤ 1 / 4 := (le_max_left _ _).trans (hN k)
      rw [abs_div, abs_of_pos hb, div_le_iff₀ hb] at h1; linarith
    have hit : ∀ n k, |(u k).2.1| ≤ CL * ε ^ (2 : ℝ) + b * (1 / 2) ^ n := by
      intro n
      have h0 : 0 ≤ CL * ε ^ (2 : ℝ) := by positivity
      induction n with
      | zero => intro k; have := hB k; simp only [pow_zero, mul_one]; linarith
      | succ n ih =>
        intro k
        have h1 := hr k; have h2 := ih (k + 1)
        have h3 : b * (1 / 2 : ℝ) ^ (n + 1) = b * (1 / 2 : ℝ) ^ n / 2 := by rw [pow_succ]; ring
        rw [h3]
        have h4 : 2 * |(u k).2.1| ≤ CL * ε ^ (2 : ℝ) + b * (1 / 2 : ℝ) ^ n + CL * ε ^ (2 : ℝ) := h1.trans (by gcongr)
        linarith
    intro k
    have hl : Tendsto (fun n : ℕ => CL * ε ^ (2 : ℝ) + b * (1 / 2 : ℝ) ^ n) atTop (𝓝 (CL * ε ^ (2 : ℝ) + b * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul b).const_add _
    rw [mul_zero, add_zero] at hl
    exact ge_of_tendsto' hl fun n => hit n k
  · have h1 : ∀ k, orb (fun k => step (L ^ ((3 + ε) / 2)) (rho' (F k) a b d cw) (U' (F k) a b d cw)) (μ' / b, v₀) k ∈
        box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) := fun k => by
      rw [mem_box' ha hb hd hc, toState_orb ha hb hd hc h.lam_eq, hto, mul_div_cancel₀ _ hb.ne']; exact hμ' k
    have := NonAuto.critical_unique hlip h1 hzb
    rw [← this, mul_div_cancel₀ _ hb.ne']

/-- **引理 14.3(b)**：`u` 是 `f_{(k)}` 的留在 `B(1/4)` 中的轨道，沿它 `‖f_{(k)}(u_k) - f(u_k)‖ ≤ C L^{-2k}`；
`uc` 是 `f` 的临界轨道。则 `‖u_k - uc_k‖ → 0`。 -/
theorem lemma_14_3_b {Fu : FlowMap 𝓡 𝓦} {K₀' CL' C : ℝ} (hFu : B1314 Fu L ε K₀' CL' cw) (hs' : Small L ε K₀' CL')
    (hL : (65536 : ℝ) ≤ L) {u uc : ℕ → State 𝓡 𝓦} (hu : ∀ k, boxNorm ε cw (u k) ≤ 1 / 4)
    (huc : ∀ k, boxNorm ε cw (uc k) ≤ 1 / 4) (huce : ∀ k, uc (k + 1) = Fu.f (uc k))
    (hd : ∀ k, boxNorm ε cw (u (k + 1) - Fu.f (u k)) ≤ C * (L ^ (2 * k))⁻¹) :
    Tendsto (fun k => boxNorm ε cw (u k - uc k)) atTop (𝓝 0) := by
  have hB := hFu.bounds hL hs'
  have hlip := flowLip hB
  have hε := hs'.pos
  have hc := hB.c_pos
  have ha := hB.a_pos
  have hb := hB.b_pos
  have hd0 := hB.d_pos
  set a := ε ^ (3 / 2 : ℝ) with ha'
  set b := ε ^ (2 - 1 / 64 : ℝ) with hb'
  set d := ε ^ (11 / 4 - 1 / 64 : ℝ) with hd'
  have hto := toState_ofState (𝓡 := 𝓡) (𝓦 := 𝓦) ha.ne' hb.ne' hd0.ne' hc.ne'
  have hof := ofState_toState (𝓡 := 𝓡) (𝓦 := 𝓦) ha.ne' hb.ne' hd0.ne' hc.ne'
  have hmem : ∀ v : State 𝓡 𝓦, boxNorm ε cw v ≤ 1 / 4 → ofState a b d cw v ∈ box (ℝ × 𝓡 × 𝓦) (1 / 4) (1 / 4) :=
    fun v hv => by rw [mem_box' ha hb hd0 hc, hto]; exact hv
  have hstep : ∀ v : State 𝓡 𝓦, step Fu.lam (rho' Fu a b d cw) (U' Fu a b d cw) (ofState a b d cw v) =
      ofState a b d cw (Fu.f v) := fun v => by
    rw [← hof (step Fu.lam (rho' Fu a b d cw) (U' Fu a b d cw) (ofState a b d cw v)), toState_step' ha hb hd0 hc, hto]
  have hsub : ∀ v v' : State 𝓡 𝓦, ‖ofState a b d cw v - ofState a b d cw v'‖ = boxNorm ε cw (v - v') := fun v v' => by
    have h1 : ofState a b d cw v - ofState a b d cw v' = ofState a b d cw (v - v') := by
      simp only [ofState, Prod.fst_sub, Prod.snd_sub, sub_div, smul_sub, Prod.mk_sub_mk]
    rw [h1, norm_ofState hd0 hc]; rfl
  have he : Tendsto (fun k : ℕ => C * (L ^ (2 * k))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (L ^ 2)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by nlinarith))
    have h2 := h1.const_mul C
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    rw [inv_pow, pow_mul]
  have hη : 0 ≤ K₀' * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ) ∨ K₀' < 0 := by
    rcases lt_or_ge K₀' 0 with h | h
    · exact Or.inr h
    · left; positivity
  have key := NonAuto.tendsto_critical (η := max (K₀' * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ)) 0) (ρ := 1 + ε)
    (e := fun k => C * (L ^ (2 * k))⁻¹) (lam := Fu.lam) (r := 1 / 4) (r' := 1 / 4)
    (ρh := rho' Fu a b d cw) (Uh := U' Fu a b d cw) (κ := 1 - ε)
    ⟨hlip.κ_nonneg, hlip.κ_le, hlip.ρ_gt, by
      rcases max_cases (K₀' * L ^ (3 / 2 : ℝ) * ε ^ (1 / 2 + 1 / 64 : ℝ)) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact hlip.gap
      · rw [hFu.lam_eq, add_zero]
        have : L ≤ L ^ ((3 + ε) / 2) := by
          calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        linarith [hs'.half], hlip.U_lip, fun z hz z' hz' => (hlip.rho_lip z hz z' hz').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    (by linarith) (le_max_right _ _) (a := fun k => ofState a b d cw (uc k)) (b := fun k => ofState a b d cw (u k))
    (fun k => hmem _ (huc k)) (fun k => hmem _ (hu k)) (fun k => by rw [hstep, huce])
    (fun k => by rw [hstep, hsub]; exact hd k) he
  simpa only [hsub] using key

section plus

variable {𝓡p : Type*} [NormedAddCommGroup 𝓡p] [NormedSpace ℝ 𝓡p]

/-- 由 `n₀ = 10` 的空间到 `n₀ = 9` 的空间。 -/
def incl (ι : 𝓡p →ₗ[ℝ] 𝓡) (u : State 𝓡p 𝓦) : State 𝓡 𝓦 := (u.1, u.2.1, ι u.2.2.1, u.2.2.2)

lemma boxNorm_incl {ι : 𝓡p →ₗ[ℝ] 𝓡} (hι : ∀ R, ‖ι R‖ ≤ ‖R‖) (hε : 0 < ε) (u : State 𝓡p 𝓦) :
    boxNorm ε cw (incl ι u) ≤ boxNorm ε cw u := by
  have hd : 0 < ε ^ (11 / 4 - 1 / 64 : ℝ) := Real.rpow_pos_of_pos hε _
  refine max_le_max le_rfl (max_le_max le_rfl (max_le_max ?_ le_rfl))
  exact div_le_div_of_nonneg_right (hι _) hd.le

/-- **引理 14.3**，与引理 14.2(b) 合起来的形式。`Fp k` 是同一个 `f_{(k)}` 在 `‖·‖⁺`（`n₀ = 10`）的空间中的样子；
引理 14.2(b) 只需对 `‖u‖⁺ ≤ 1/4` 成立。 -/
theorem lemma_14_3 {Fp : ℕ → FlowMap 𝓡p 𝓦} {ι : 𝓡p →ₗ[ℝ] 𝓡} (hι : ∀ R, ‖ι R‖ ≤ ‖R‖)
    (hint : ∀ k u, (F k).f (incl ι u) = incl ι ((Fp k).f u)) (hFp : BK Fp L ε K₀ CL cw) (h : BK F L ε K₀ CL cw)
    (hL : (65536 : ℝ) ≤ L) (hs : SmallK L ε K₀ CL) {Fu : FlowMap 𝓡 𝓦} (hFu : B1314 Fu L ε K₀ CL cw) {C : ℝ}
    (h142 : ∀ k, ∀ u : State 𝓡p 𝓦, boxNorm ε cw u ≤ 1 / 4 →
      boxNorm ε cw ((F k).f (incl ι u) - Fu.f (incl ι u)) ≤ C * (L ^ (2 * k))⁻¹) {g₀ : ℝ}
    (hg : |g₀| ≤ 1 / 32 * ε ^ (3 / 2 : ℝ)) :
    ∃ μ₀ : ℝ, (∀ k, boxNorm ε cw (orb (fun k => (Fp k).f) (g₀, μ₀, 0, 0) k) ≤ 1 / 4) ∧
      (∀ k, boxNorm ε cw (orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k) ≤ 1 / 4) ∧
      (∀ k, |(orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k).2.1| ≤ CL * ε ^ (2 : ℝ)) ∧
      (∀ μ', (∀ k, boxNorm ε cw (orb (fun k => (F k).f) (g₀, μ', 0, 0) k) ≤ 1 / 4) → μ' = μ₀) ∧
      ∀ uc : ℕ → State 𝓡 𝓦, (∀ k, boxNorm ε cw (uc k) ≤ 1 / 4) → (∀ k, uc (k + 1) = Fu.f (uc k)) →
        Tendsto (fun k => boxNorm ε cw (orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k - uc k)) atTop (𝓝 0) := by
  obtain ⟨μ₀, h1, -, -, -⟩ := lemma_14_3_a hFp hL hs hg
  obtain ⟨μ₁, h2, -, h3, h4⟩ := lemma_14_3_a h hL hs hg
  have horb : ∀ k, orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k = incl ι (orb (fun k => (Fp k).f) (g₀, μ₀, 0, 0) k) := by
    intro k
    induction k with
    | zero => simp only [orb, incl, map_zero]
    | succ k ih => rw [orb, orb, ih, hint]
  have h5 : ∀ k, boxNorm ε cw (orb (fun k => (F k).f) (g₀, μ₀, 0, 0) k) ≤ 1 / 4 := fun k => by
    rw [horb]; exact (boxNorm_incl hι hs.sm.pos _).trans (h1 k)
  have h6 := h4 μ₀ h5
  subst h6
  refine ⟨μ₀, h1, h5, h3, h4, fun uc huc huce => ?_⟩
  refine lemma_14_3_b hFu hs.sm hL h5 huc huce (C := C) fun k => ?_
  rw [orb, horb k]
  exact h142 k _ (h1 k)

end plus

end main

end BMS

end ConformalPhi4
