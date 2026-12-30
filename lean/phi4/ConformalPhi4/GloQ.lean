/-
常数与 `J`、`D` 无关；推论 15.13 的最终形式。
-/
import ConformalPhi4.GloP

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

section low

variable {s : SD} (v : VB s) (J : ℕ) (Ds : Finset Pos)

lemma low_cg : cg 0 (K0 (s.low J Ds)) = cg 0 (K0 s) := by
  have a1 : ∀ (s : SD) (b : Sm) (K : SD.Cut s), (SD.cpt K b).Hg = 216 * n1 s.D.ρ / s.D.ig := fun _ _ _ => rfl
  have a2 : ∀ (s : SD) (b : Sm) (K : SD.Cut s), (SD.cpt K b).HQ (SD.Ce s.N) = 576 * n1 s.D.ρ * SD.Ce s.N * (s.L : ℝ) ^ 2 / s.D.ig := fun _ _ _ => rfl
  have a3 : ∀ (s : SD) (b : Sm), (s.alg b).L = s.L := fun _ _ => rfl
  rw [cg, cg, CGg, CGg, a1, a1, a2, a2, a3, a3]; rfl

lemma low_θ : θv (v.low J Ds) = θv v := by
  have h : Ca (v.low J Ds) = Ca v := by unfold Ca; rw [low_cg]; rfl
  unfold θv; rw [h]

lemma low_Nθ (mw : ℕ) : Nθ (v.low J Ds) mw = Nθ v mw := by unfold Nθ; rw [low_θ]; rfl

lemma low_Θ : Θv (v.low J Ds) = Θv v := by unfold Θv; rw [low_θ]

lemma low_Kv (mw : ℕ) : Md.Kv (v.low J Ds) mw = Md.Kv v mw := by unfold Md.Kv; rw [low_Nθ, low_Θ, low_cg]; rfl

lemma low_nJ : nJ (s.low J Ds) (r1 (s.low J Ds)) = (4 * (s.L : ℝ) + 1) ^ 3 := by
  have hL : 0 < (s.L : ℝ) := s.L0
  show (2 * ((2 * s.L ^ (J + 1) : ℕ) : ℝ) / (s.L : ℝ) ^ J + 1) ^ 3 = _
  push_cast
  congr 1; rw [pow_succ]; field_simp; ring

lemma low_Bκ (Cg : ℝ) : Bκ (v.low J Ds) Cg = Bκ v Cg := rfl

lemma low_Aκ (Cg κ K : ℝ) : Aκ (v.low J Ds) Cg κ K = Aκ v Cg κ K := rfl

lemma low_Cω : Cω (s.low J Ds) = s.ϱ ^ 2 + 2 / lam s * (1 + qϱ s * ((s.L : ℝ) ^ 6 + (4 * (s.L : ℝ) + 1) ^ 3)) := by
  unfold Cω; rw [low_nJ]; rfl

lemma SMw.low {v : VB s} {η : ℝ} {mw : ℕ} (M : SMw v η mw) : SMw (v.low J Ds) η mw := ⟨M.m1, M.s1, M.η0, M.h⟩

end low

namespace Md

open Classical in
section

variable {m : Md} {v : VB m.s} {J : ℕ} {Ds : Finset Pos} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲) {η : ℝ} {mw : ℕ} {r r' : ℤ} {S S₄ T₄ τ : ℝ}

/-- `κ` 的值与 `J` 无关。 -/
lemma low_PB (h : HΔ m.s) : PB v J Ds h = 3 * Mc' m.s h (m.s.N + 5) ^ 2 * (Bκ v (Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) * (36 * I4 * ((m.s.L : ℝ) ^ 6 + 2 / v.g₀))) := rfl

variable (v mw) in
/-- 与 `J` 无关的 `κ`。 -/
noncomputable def κu (h : HΔ m.s) : ℝ := (4 * (c0 m.s * (3 * Mc' m.s h (m.s.N + 5) ^ 2 * (Bκ v (Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) * (36 * I4 * ((m.s.L : ℝ) ^ 6 + 2 / v.g₀)))) * Kv v mw + 1))⁻¹

lemma low_κ (h : HΔ m.s) : κs v J Ds mw h = κu v mw h := by unfold κs κu; rw [low_PB, low_Kv]

variable (v J Ds 𝒲 mw T₄ τ) in
/-- 右边的全部量。 -/
noncomputable def Φb (d : ℝ) (k q : ℕ) : ℝ := 1 + Dt (m.lo J Ds) + δδ v 𝒲 ^ 2 + T₄ + τ + ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) * Real.log (2 / ZZ 𝒲) +
  θv v ^ k * (Real.log (1 / ZZ 𝒲) + Cr (v.low J Ds)) + (1 / 2) ^ q * Real.log (2 / ZZ 𝒲)

variable (v mw) in
/-- 第一个常数：能量的常数项。 -/
noncomputable def k1' : ℝ := Kv v mw * (2 + 4 * 247 ^ 3) + 1

variable (v mw) in
/-- 第二个常数。 -/
noncomputable def k2' (h : HΔ m.s) : ℝ :=
  3 * (8 + 32 * Real.exp (Cdec m.s h (m.s.N + 5) / 2)) +
  3 * (Mc' m.s h (m.s.N + 5) ^ 2 * (2 * (Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) ^ 2 * (1 + I4) ^ 2 / κu v mw h + 144 * I4 ^ 2 * (cU v * (40 * cSm m.s * (Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)))) ^ 2 / κu v mw h + 16 +
    κu v mw h * Bκ v (Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) * (36 * I4 * (((m.s.L : ℝ) ^ 6 + 2 / v.g₀) * k1' v mw + (4 * (m.s.L : ℝ) + 1) ^ 3)) + 64 * Real.exp (Cdec m.s h (m.s.N + 5) / 2))) +
  3 * (4 * Cdec m.s h (m.s.N + 5))

variable (v mw) in
/-- 第三个常数。 -/
noncomputable def k3' (h : HΔ m.s) : ℝ := c0 m.s * (36 * Cdec m.s h (m.s.N + 5)) + 2 * (1 + c0 m.s * k2' v mw h)

lemma κu_pos (h : HΔ m.s) : 0 < κu v mw h := by rw [← low_κ (J := 0) (Ds := ∅)]; exact κs_pos h

lemma k1_nonneg : 0 ≤ k1' v mw := by have := Kv_nonneg v mw; unfold k1'; positivity

lemma k2_nonneg (h : HΔ m.s) : 0 ≤ k2' v mw h := by
  have h1 := κu_pos (v := v) (mw := mw) h; have h2 := I4_nonneg; have h3 := v.g0; have h4 := k1_nonneg (v := v) (mw := mw); have h5 := m.s.L0
  have h6 : 0 ≤ Bκ v (Cdec m.s h (m.s.N + 5) / Mc' m.s h (m.s.N + 5)) := by unfold Bκ; positivity
  have h7 := (Cdec_spec m.s h (m.s.N + 5)).1
  unfold k2'; positivity

lemma k3_nonneg (h : HΔ m.s) : 0 ≤ k3' v mw h := by
  have h1 := c0_pos m.s; have h2 := k2_nonneg (v := v) (mw := mw) h; have h7 := (Cdec_spec m.s h (m.s.N + 5)).1
  unfold k3'; positivity

include G in
/-- `Φ` 的各项。 -/
lemma Φ_parts (hT : 0 ≤ T₄) (hτ : 0 ≤ τ) (hρ : 0 ≤ m.s.ρ₀) {d : ℝ} (hd : 0 ≤ d) (k q : ℕ) :
    0 ≤ δδ v 𝒲 ∧ 0 ≤ ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) * Real.log (2 / ZZ 𝒲) ∧ 0 ≤ θv v ^ k * (Real.log (1 / ZZ 𝒲) + Cr (v.low J Ds)) ∧ 0 ≤ (1 / 2 : ℝ) ^ q * Real.log (2 / ZZ 𝒲) := by
  have h7 : 0 ≤ Real.log (1 / ZZ 𝒲) := Real.log_nonneg ((one_le_div G.ZZ_pos).2 G.ZZ_le)
  have h8 := Cr_nonneg (v.low J Ds) (show 0 ≤ (m.lo J Ds).ρ₀ from hρ); have h9 := (θv_pos v).le
  have hl : 0 ≤ Real.log (2 / ZZ 𝒲) := Real.log_nonneg (by rw [le_div_iff₀ G.ZZ_pos]; linarith [G.ZZ_le])
  have hL := m.s.L0
  exact ⟨G.δ_nonneg, by positivity, by positivity, by positivity⟩

lemma Dt_lo : Dt (m.lo J Ds) ≤ 4 * 247 ^ 3 * J := by
  unfold Dt; split_ifs
  · positivity
  · exact le_rfl

include G in
/-- 余项的界。 -/
lemma E0_Φ (hT : 0 ≤ T₄) (hτ : 0 ≤ τ) (hρ : 0 ≤ m.s.ρ₀) (h : HΔ m.s) {d : ℝ} (hd : 0 ≤ d) (k q : ℕ) :
    VBd v J Ds 𝒲 mw 0 0 T₄ k ≤ k1' v mw * Φb v J Ds 𝒲 T₄ τ d k q ∧ E0 v J Ds 𝒲 mw T₄ τ h d k ≤ (1 + c0 m.s * k2' v mw h) * Φb v J Ds 𝒲 T₄ τ d k q := by
  obtain ⟨p1, p2, p3, p4⟩ := Φ_parts (v := v) (J := J) (Ds := Ds) G hT hτ hρ hd k q
  set Φ := Φb v J Ds 𝒲 T₄ τ d k q with hΦ
  set δ := δδ v 𝒲 with hδ
  set sL := ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ) * Real.log (2 / ZZ 𝒲) with hsL
  set tk := θv v ^ k * (Real.log (1 / ZZ 𝒲) + Cr (v.low J Ds)) with htk
  set tq := (1 / 2 : ℝ) ^ q * Real.log (2 / ZZ 𝒲) with htq
  have eΦ : Φ = 1 + Dt (m.lo J Ds) + δ ^ 2 + T₄ + τ + sL + tk + tq := rfl
  have hJ0 : 0 ≤ Dt (m.lo J Ds) := Dt_nonneg
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg _
  have hΦ1 : 1 ≤ Φ := by rw [eΦ]; linarith
  have hK := Kv_nonneg v mw
  have hδΦ : δ ≤ 1 + δ ^ 2 := by nlinarith [sq_nonneg (δ - 1)]
  have a1 : VBd v J Ds 𝒲 mw 0 0 T₄ k ≤ k1' v mw * Φ := by
    have h1 : 1 + 0 + 0 + T₄ + Dt (m.lo J Ds) + δ ≤ (2 + 4 * 247 ^ 3) * Φ := by
      have h2 : Dt (m.lo J Ds) ≤ Φ := by rw [eΦ]; linarith
      have h3 : 1 + T₄ + δ ≤ 2 * Φ := by rw [eΦ]; linarith
      linarith
    have h4 : tk ≤ Φ := by rw [eΦ]; linarith
    unfold VBd k1'
    rw [low_Kv, low_θ]
    calc _ ≤ Kv v mw * ((2 + 4 * 247 ^ 3) * Φ) + Φ := add_le_add (mul_le_mul_of_nonneg_left h1 hK) h4
      _ = _ := by ring
  refine ⟨a1, ?_⟩
  have hκ := κu_pos (v := v) (mw := mw) h
  have hI := I4_nonneg; have hg0 := v.g0; have hL := m.s.L0; have hk1 := k1_nonneg (v := v) (mw := mw)
  have hC1 := (Cdec_spec m.s h (m.s.N + 5)).1
  have a2 : PTd v J Ds 𝒲 h (m.s.N + 5) d (κs v J Ds mw h) (VBd v J Ds 𝒲 mw 0 0 T₄ k) ≤ k2' v mw h * Φ := by
    rw [low_κ]
    unfold PTd NBd k2'
    rw [low_nJ, low_Bκ, low_Aκ]
    set C := Cdec m.s h (m.s.N + 5); set Mn := Mc' m.s h (m.s.N + 5); set κ := κu v mw h; set B := Bκ v (C / Mn)
    set V := VBd v J Ds 𝒲 mw 0 0 T₄ k; set lg := (m.s.L : ℝ) ^ 6 + 2 / v.g₀; set n₁ := (4 * (m.s.L : ℝ) + 1) ^ 3
    have hB : 0 ≤ B := by unfold B Bκ; positivity
    have hlg : 0 ≤ lg := by positivity
    have hn₁ : 0 ≤ n₁ := by positivity
    set E := Real.exp (C / 2)
    have hE : 0 < E := Real.exp_pos _
    have b1 : 3 * (8 * δ ^ 2 + 32 * E) ≤ 3 * (8 + 32 * E) * Φ := by
      have h1 : δ ^ 2 ≤ Φ := by rw [eΦ]; linarith
      have h2 : 32 * E ≤ 32 * E * Φ := le_mul_of_one_le_right (by positivity) hΦ1
      linarith
    have b2 : 4 * (C * ((m.s.L : ℝ) ^ J / d) ^ (438 / 100 : ℝ)) * Real.log (2 / ZZ 𝒲) ≤ 4 * C * Φ := by
      have h1 : sL ≤ Φ := by rw [eΦ]; linarith
      calc _ = 4 * C * sL := by rw [hsL]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    set q1 := 2 * (C / Mn) ^ 2 * (1 + I4) ^ 2 / κ + 144 * I4 ^ 2 * (cU v * (40 * cSm m.s * (C / Mn))) ^ 2 / κ with hq1
    have hq10 : 0 ≤ q1 := by positivity
    have b3 : Aκ v (C / Mn) κ (2 * δ) ≤ (q1 + 16) * Φ := by
      have h1 : Aκ v (C / Mn) κ (2 * δ) = q1 + 16 * δ ^ 2 := by unfold Aκ; rw [hq1]; ring
      have h2 : δ ^ 2 ≤ Φ := by rw [eΦ]; linarith
      have h3 : q1 ≤ q1 * Φ := le_mul_of_one_le_right hq10 hΦ1
      rw [h1]; linarith
    have b4 : κ * B * (36 * I4 * (lg * V + n₁)) ≤ κ * B * (36 * I4 * (lg * k1' v mw + n₁)) * Φ := by
      have h1 : lg * V + n₁ ≤ (lg * k1' v mw + n₁) * Φ := by
        have h2 := mul_le_mul_of_nonneg_left a1 hlg
        have h3 : n₁ ≤ n₁ * Φ := le_mul_of_one_le_right hn₁ hΦ1
        linarith
      calc _ ≤ κ * B * (36 * I4 * ((lg * k1' v mw + n₁) * Φ)) := by gcongr
        _ = _ := by ring
    have b5 : 64 * E ≤ 64 * E * Φ := le_mul_of_one_le_right (by positivity) hΦ1
    have b6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add b3 b4) b5) (sq_nonneg Mn)
    calc _ ≤ 3 * (8 + 32 * E) * Φ + 3 * (Mn ^ 2 * ((q1 + 16) * Φ + κ * B * (36 * I4 * (lg * k1' v mw + n₁)) * Φ + 64 * E * Φ)) + 3 * (4 * C * Φ) := by linarith
      _ = _ := by rw [hq1]; ring
  have hc := c0_pos m.s
  unfold E0
  have h1 : τ / 4 ≤ Φ := by rw [eΦ]; linarith
  have h2 := mul_le_mul_of_nonneg_left a2 hc.le
  linarith

end

end Md

end FC

end Flow

end ConformalPhi4
