/-
更高阶的导数的噪声范数 `om n c` 的二阶矩（`n` 任意），由条件相对熵控制。
-/
import ConformalPhi4.GloT

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {b : Sm} {v : VB s} {W : ((s.alg b).C → Yc) → ℝ≥0∞}

/-- 指数矩，`n` 阶。 -/
lemma exp_intn (s : SD) (n : ℕ) (c : Blk) : Integrable (fun ξ => Real.exp (s.D.lam0 s.L n * s.D.om s.L n c ξ ^ 2)) (stdγ ℕ) ∧ ∫ ξ, Real.exp (s.D.lam0 s.L n * s.D.om s.L n c ξ ^ 2) ∂(stdγ ℕ) ≤ 2 * nw n := by
  have h1 := s.D.om_exp (L3 s) n c
  have hm : Measurable fun ξ => Real.exp (s.D.lam0 s.L n * s.D.om s.L n c ξ ^ 2) := (((s.D.om_meas _ c).pow_const 2).const_mul _).exp
  have hi : Integrable (fun ξ => Real.exp (s.D.lam0 s.L n * s.D.om s.L n c ξ ^ 2)) (stdγ ℕ) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  have h2 := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have h3 : ENNReal.ofReal (∫ ξ, Real.exp (s.D.lam0 s.L n * s.D.om s.L n c ξ ^ 2) ∂(stdγ ℕ)) ≤ ENNReal.ofReal (2 * nw n) := by rw [h2]; exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (by have := nw_pos n; positivity)).1 h3

lemma nw_ge1 (n : ℕ) : 1 ≤ nw n := by
  unfold nw; exact_mod_cast Finset.card_pos.2 ⟨[], mem_wds.2 (Nat.zero_le _)⟩

/-- **一个已揭示的胞腔的噪声的函数由条件相对熵控制。** -/
theorem one_bd (hW : Wt W) (K : SD.Cut s) (p : Blk → Prop) (c₀ : (s.alg b).C) (hp : p c₀.1) (hr : ∀ σ, c₀ ∈ Ef (St b K) σ) {f : Xc → ℝ} (hf : Measurable f) (hf0 : ∀ ξ, 0 ≤ f ξ)
    (hfi : Integrable (fun y : Yc => f y.1) γY) {M : ℝ} (hM : 0 ≤ M) (he : Integrable (fun ξ => Real.exp (f ξ)) (stdγ ℕ)) (hm : Real.log (∫ ξ, Real.exp (f ξ) ∂(stdγ ℕ)) ≤ M) :
    ∫ σ, f (σ c₀).1 ∂(νW b W) ≤ ∫ σ, hh b K W p σ ∂(νW b W) + M * ∫ σ, nn b K p σ ∂(νW b W) := by
  set F : (s.alg b).C → Xc → ℝ := fun c => if c = c₀ then f else fun _ => 0 with hF
  have F1 : ∀ c, Measurable (F c) := fun c => by rw [hF]; dsimp only; split_ifs <;> [exact hf; exact measurable_const]
  have F2 : ∀ c x, 0 ≤ F c x := fun c x => by rw [hF]; dsimp only; split_ifs <;> [exact hf0 x; exact le_rfl]
  have F3 : ∀ c, Integrable (fun x => Real.exp (F c x)) (stdγ ℕ) := fun c => by
    by_cases h : c = c₀
    · have e : F c = f := by rw [hF]; exact if_pos h
      rw [e]; exact he
    · have e : F c = fun _ => 0 := by rw [hF]; exact if_neg h
      rw [e]; exact integrable_const _
  have F4 : ∀ c, Real.log (∫ x, Real.exp (F c x) ∂(stdγ ℕ)) ≤ M := fun c => by
    by_cases h : c = c₀
    · have e : F c = f := by rw [hF]; exact if_pos h
      rw [e]; exact hm
    · have e : F c = fun _ => 0 := by rw [hF]; exact if_neg h
      rw [e]; simpa using hM
  have F5 : ∀ c, Integrable (fun y : Yc => F c y.1) γY := fun c => by
    by_cases h : c = c₀
    · have e : F c = f := by rw [hF]; exact if_pos h
      rw [e]; exact hfi
    · have e : F c = fun _ => 0 := by rw [hF]; exact if_neg h
      rw [e]; exact integrable_const _
  have h1 := ent_sum_p (S := St b K) hW (fun c => p c.1) F1 F2 (m := fun _ => M) F3 F4
  have i1 : Integrable (sE b K p fun c y => F c y.1) (νW b W) := sE_ν hW p F5
  have i2 := (hh_ν (b := b) (K := K) hW p).add ((nn_ν (b := b) (K := K) hW p).const_mul M)
  have m1 : Measurable fun σ => ENNReal.ofReal (sE b K p (fun c y => F c y.1) σ) := (sE_meas b K p fun c => (F1 c).comp measurable_fst).ennreal_ofReal
  have m2 : Measurable fun σ => ENNReal.ofReal (hh b K W p σ + M * nn b K p σ) := ((hh_meas b K hW p).add ((sE_meas b K p fun _ => measurable_const).const_mul _)).ennreal_ofReal
  have h2 := toR (f := sE b K p fun c y => F c y.1) (g := fun σ => hh b K W p σ + M * nn b K p σ) i1 i2 (sE_nonneg p fun c y => F2 _ _)
    (fun σ => add_nonneg (hh_nonneg _ _ _ _) (mul_nonneg hM (sE_nonneg p (fun _ _ => zero_le_one) σ))) (by
      rw [lint_ν b hW m1, lint_ν b hW m2]
      refine le_trans (le_of_eq (lintegral_congr fun σ => ?_)) (h1.trans (le_of_eq (lintegral_congr fun σ => ?_)))
      · rw [← sE_psum b K p fun c y => F2 _ _]
      · congr 1
        rw [psum_all, hh_eq b K hW, nn, sE, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun c hc => ?_]
        · simp only [mul_one]
        · have := hc_nonneg hW (pre_spec (S := St b K) rfl (Finset.mem_filter.1 hc).1).1 σ
          positivity)
  rw [integral_add (hh_ν hW p) ((nn_ν hW p).const_mul _), integral_const_mul] at h2
  refine le_trans (integral_mono ((integrable_comp_eval (μ := fun _ : (s.alg b).C => γY) (i := c₀) hfi).mono_measure (νW_le b hW)) i1 fun σ => ?_) h2
  have h3 : F c₀ = f := by rw [hF]; exact if_pos rfl
  have h4 := Finset.single_le_sum (s := (Ef (St b K) σ).filter fun c => p c.1) (f := fun d => F d (σ d).1) (fun d _ => F2 d _) (Finset.mem_filter.2 ⟨hr σ, hp⟩)
  dsimp only at h4 ⊢
  rw [h3] at h4
  exact h4

/-- `om n c` 的常数。 -/
noncomputable def Cωn (s : SD) (n : ℕ) : ℝ := (s.D.lam0 s.L n)⁻¹ * (1 + Real.log (2 * nw n) * ((s.L : ℝ) ^ 6 + nJ s (r1 s)))

lemma l2n_nonneg (n : ℕ) : 0 ≤ Real.log (2 * nw n) := Real.log_nonneg (by have := nw_ge1 n; linarith)

lemma Cωn_nonneg (n : ℕ) : 0 ≤ Cωn s n := by
  have := s.D.lam0_pos s.odd.pos n; have := l2n_nonneg n; have := nJ_nonneg (s := s) (r1 s); have := s.L0
  unfold Cωn; positivity

/-- 固定最粗的场时 `(om n c)²` 的界。 -/
lemma omn_fix (n : ℕ) (hW : Wt W) {c : Blk} (hD : cpos s c ∈ s.Ds) (c' : (s.alg b).C) (hc : c'.1 = c) :
    Integrable (fun σ => s.D.om s.L n c (σ c').1 ^ 2) (νW b W) ∧ ∫ σ, s.D.om s.L n c (σ c').1 ^ 2 ∂(νW b W) ≤ Cωn s n * (Vq v b W (cpos s c) (r1 s) + Z0 b W) := by
  have hν := νW_fin b hW
  have hl := s.D.lam0_pos s.odd.pos n; have hq := l2n_nonneg n; have hZ := (Z0_pos b hW).le
  set l := s.D.lam0 s.L n with hld
  set M := Real.log (2 * nw n) with hMd
  have hr := r1_ge (s := s)
  have hn := nJ_nonneg (s := s) (r1 s)
  have h0 : Integrable (fun y : Yc => s.D.om s.L n c y.1 ^ 2) γY := (om_pow_int s.D (L3 s) n c 2).comp_fst (stdγ ℕ)
  have hi : Integrable (fun σ => s.D.om s.L n c (σ c').1 ^ 2) (νW b W) :=
    (integrable_comp_eval (μ := fun _ : (s.alg b).C => γY) (i := c') h0).mono_measure (νW_le b hW)
  refine ⟨hi, ?_⟩
  obtain ⟨e1, e2⟩ := exp_intn s n c
  have hp : InR s.L (cpos s c) (s.L ^ s.J) c'.1 := fun k => by
    rw [hc]; show |ctr s.L c k - ctr s.L c k| ≤ _; rw [sub_self, abs_zero]; positivity
  have hlog : Real.log (∫ ξ, Real.exp (l * s.D.om s.L n c ξ ^ 2) ∂(stdγ ℕ)) ≤ M := Real.log_le_log (integral_exp_pos e1) e2
  have m1 := one_bd (b := b) hW (K0 s) (InR s.L (cpos s c) (s.L ^ s.J)) c' hp (fun σ => rev_c hD c' hc (K0 s) σ) (f := fun ξ => l * s.D.om s.L n c ξ ^ 2)
    (((s.D.om_meas _ c).pow_const 2).const_mul _) (fun ξ => by positivity) (h0.const_mul _) hq e1 hlog
  have m2 := nn_E (b := b) hW (z := cpos s c) hr
  have m3 : ∫ σ, hh b (K0 s) W (InR s.L (cpos s c) (s.L ^ s.J)) σ ∂(νW b W) ≤ aE b W (cpos s c) (r1 s) := aE_mono hW (by omega)
  rw [integral_const_mul] at m1
  set I := ∫ σ, s.D.om s.L n c (σ c').1 ^ 2 ∂(νW b W)
  set a := aE b W (cpos s c) (r1 s); set x := xE b W (cpos s c) (r1 s); set Z := Z0 b W; set n₁ := nJ s (r1 s)
  have ha : 0 ≤ a := aE_nonneg
  have hx : 0 ≤ x := xE_nonneg
  have he : 0 ≤ v.g₀ / 2 * eE b W (cpos s c) (r1 s) := mul_nonneg (by have := v.g0; positivity) eE_nonneg
  have hV : Vq v b W (cpos s c) (r1 s) = a + v.g₀ / 2 * eE b W (cpos s c) (r1 s) + x := Vq_eq v
  have hL := s.L0
  have h4 : l * I ≤ a + M * ((s.L : ℝ) ^ 6 * x + n₁ * Z) := m1.trans (add_le_add m3 (mul_le_mul_of_nonneg_left m2 hq))
  have h6 : a + M * ((s.L : ℝ) ^ 6 * x + n₁ * Z) ≤ (1 + M * ((s.L : ℝ) ^ 6 + n₁)) * (Vq v b W (cpos s c) (r1 s) + Z) := by
    rw [hV]
    set e := v.g₀ / 2 * eE b W (cpos s c) (r1 s)
    have p1 : 0 ≤ M * (s.L : ℝ) ^ 6 * (a + e + Z) := by positivity
    have p2 : 0 ≤ M * n₁ * (a + e + x) := by positivity
    linarith
  calc I = l⁻¹ * (l * I) := by field_simp
    _ ≤ l⁻¹ * ((1 + M * ((s.L : ℝ) ^ 6 + n₁)) * (Vq v b W (cpos s c) (r1 s) + Z)) := mul_le_mul_of_nonneg_left (h4.trans h6) (by positivity)
    _ = _ := by unfold Cωn; ring

lemma low_Cωn (J : ℕ) (Ds : Finset Pos) (n : ℕ) : Cωn (s.low J Ds) n = (s.D.lam0 s.L n)⁻¹ * (1 + Real.log (2 * nw n) * ((s.L : ℝ) ^ 6 + (4 * (s.L : ℝ) + 1) ^ 3)) := by
  unfold Cωn; rw [low_nJ]; rfl

end

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r r' : ℤ} {S S₄ T₄ τ : ℝ} {h : HΔ m.s} {d : ℝ} {k q : ℕ}

variable (v mw) in
/-- `om n c` 的常数。 -/
noncomputable def k6' (h : HΔ m.s) (n : ℕ) : ℝ := (m.s.D.lam0 m.s.L n)⁻¹ * (1 + Real.log (2 * nw n) * ((m.s.L : ℝ) ^ 6 + (4 * (m.s.L : ℝ) + 1) ^ 3)) * (k4' v mw h + 1)

lemma k6_nonneg (h : HΔ m.s) (n : ℕ) : 0 ≤ k6' v mw h n := by
  have := k4_nonneg (v := v) (mw := mw) h; have := m.s.D.lam0_pos m.s.odd.pos n; have := l2n_nonneg n; have := m.s.L0
  unfold k6'; positivity

/-- 胞腔的噪声的平方乘权。 -/
noncomputable def omG (𝒲 : m.Om → ℝ≥0∞) (n : ℕ) (c : m.C) (u : m.Om) : ℝ≥0∞ := ENNReal.ofReal (m.s.D.om m.s.L n c.1 (u.1 c).1 ^ 2) * 𝒲 u

lemma om_msn (n : ℕ) (c : m.C) : Measurable fun u : m.Om => m.s.D.om m.s.L n c.1 (u.1 c).1 := (m.s.D.om_meas n c.1).comp ((measurable_pi_apply c).comp measurable_fst).fst

include G in
lemma omG_meas (n : ℕ) (c : m.C) : Measurable (omG 𝒲 n c) := ((om_msn n c).pow_const 2).ennreal_ofReal.mul G.meas

include G in
lemma omG_one (n : ℕ) (hJ : J ≤ m.s.J) (u : m.Om) (c : m.Cq J Ds) (hD : cpos (m.lo J Ds) c.1 ∈ Ds) :
    ∫⁻ σ, omG 𝒲 n (up1 hJ c) (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) ≤
      ENNReal.ofReal (Cωn (m.lo J Ds) n * (Vq (v.low J Ds) (m.bJ J u) (Wu J Ds 𝒲 u) (cpos (m.lo J Ds) c.1) (r1 (m.lo J Ds)) + zu J Ds 𝒲 u)) := by
  have hW := G.wt (J := J) (Ds := Ds) u
  obtain ⟨hf, h1⟩ := omn_fix (s := m.lo J Ds) (v := v.low J Ds) n hW hD c rfl
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
  symm
  refine (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun σ => sq_nonneg _)).trans ?_
  have hm : Measurable fun σ : ((m.lo J Ds).alg (m.bJ J u)).C → Yc => ENNReal.ofReal ((m.lo J Ds).D.om (m.lo J Ds).L n c.1 (σ c).1 ^ 2) :=
    ((((m.lo J Ds).D.om_meas n c.1).comp (measurable_pi_apply c).fst).pow_const 2).ennreal_ofReal
  refine (lint_ν _ hW hm).trans (lintegral_congr fun σ => ?_)
  exact congrArg (fun y : Yc => ENNReal.ofReal (m.s.D.om m.s.L n c.1 y.1 ^ 2) * 𝒲 (m.mrg J Ds σ u)) (mrg_up hJ c σ u).symm

include G in
/-- **`om n c` 的二阶矩**，`D` 为 `c` 的中心。 -/
theorem omn_bd (n : ℕ) (T : m.Tls J Ds 𝒲 (ww m J mw) η r T₄ τ) (C : Cnd m v J Ds η mw h d r r' k q) (hRg : (r : ℝ) + 2 * (m.s.L : ℝ) ^ J < m.Rg)
    (c : m.C) (hc : c.1.lev ≤ J) (hD : (fun i => ctr m.s.L c.1 i) ∈ Ds) (hcr : ∀ i, |ctr m.s.L c.1 i| + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) ≤ r') :
    ∫⁻ u, omG 𝒲 n c u ∂m.P ≤ ENNReal.ofReal (k6' v mw h n * Φb v J Ds 𝒲 T₄ τ d k q * ZZ 𝒲) := by
  obtain ⟨H, hV⟩ := hy_bd G T C hRg
  have hJ := C.hJ
  have hΦ1 := Φ_ge1 (v := v) (J := J) (Ds := Ds) G T.T40 T.τ0 C.hρ C.d0 k q
  set Φ := Φb v J Ds 𝒲 T₄ τ d k q with hΦ
  have hZ := G.ZZ_pos
  have hCω := Cωn_nonneg (s := m.lo J Ds) n
  set c' : m.Cq J Ds := ⟨c.1, (m.lo_iff c.2).2 hc⟩ with hc'
  have hup : up1 hJ c' = c := rfl
  have hrr := C.rr; have hr := C.hr
  have hout : ∀ i, 2 * (|cpos (m.lo J Ds) c.1 i| + (r1 (m.lo J Ds) + k * Dw (m.lo J Ds) mw : ℕ) + 1) ≤ m.s.ρ₀ := fun i => by
    have := hcr i; show 2 * (|ctr m.s.L c.1 i| + _ + 1) ≤ _; linarith
  have h1 : ∀ u, ∫⁻ σ, omG 𝒲 n (up1 hJ c') (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) ≤
      ENNReal.ofReal (Cωn (m.lo J Ds) n) * (RV v J Ds 𝒲 η mw k (cpos (m.lo J Ds) c.1) u + ENNReal.ofReal (zu J Ds 𝒲 u)) := fun u => by
    refine (omG_one (v := v) G n hJ u c' hD).trans ?_
    rw [ENNReal.ofReal_mul hCω]
    refine mul_le_mul_right (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)) _
    exact RV_ge G hJ (C.sm.low J C.hD) (C.M.low J Ds) k hout u
  rw [← hup, m.lint (Ds := Ds) hJ (omG_meas G n (up1 hJ c'))]
  refine (lintegral_mono h1).trans ?_
  have hm := RV_meas (v := v) G H hJ k (z := cpos (m.lo J Ds) c.1) hcr
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm, G.int_z hJ]
  have h2 := int_RV G H hJ C.hρ k (z := cpos (m.lo J Ds) c.1) hcr
  refine (mul_le_mul_right (add_le_add (h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hV hZ.le))) le_rfl) _).trans ?_
  have hk4 := k4_nonneg (v := v) (mw := mw) h
  have hΦ0 : 0 ≤ Φ := by linarith
  rw [← ENNReal.ofReal_add (by positivity) hZ.le, ← ENNReal.ofReal_mul hCω]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [low_Cωn] at hCω ⊢
  unfold k6'
  have h3 : k4' v mw h * Φ * ZZ 𝒲 + ZZ 𝒲 ≤ (k4' v mw h + 1) * Φ * ZZ 𝒲 := by nlinarith
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h3 hCω
    _ = _ := by ring

end

end Md

end FC

end Flow

end ConformalPhi4
