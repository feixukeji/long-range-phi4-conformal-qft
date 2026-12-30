/-
**定理 F**（局部泛函的收敛）：整个模型上的陈述。
-/
import ConformalPhi4.ThFD
import ConformalPhi4.Boot3

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma InsP.low {s : SD} {v : VB s} {𝒪 : Sm → ℝ} {So : Finset Blk} {c C θ : ℝ} (I : InsP v 𝒪 So c C θ) (J : ℕ) (Ds : Finset Pos) : InsP (v.low J Ds) 𝒪 So c C θ :=
  ⟨I.c0, I.C0, I.θ0, I.main⟩

namespace Md

open Classical in
section

variable {m : Md} (v : VB m.s) {J : ℕ}

/-- 观测量乘权。 -/
noncomputable def OW (𝒪 : Sm → ℝ) (u : m.Om) : ℝ≥0∞ := ENNReal.ofReal (𝒪 (m.φ u)) * m.WW₀ v u

/-- **`𝒪` 在截断的临界测度下的期望。** -/
noncomputable def EP (𝒪 : Sm → ℝ) : ℝ := (∫⁻ u, OW v 𝒪 u ∂m.P).toReal / Zc v

variable {v}

lemma OW_meas {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) : Measurable (OW v 𝒪) := (hO.comp m.φ_meas).ennreal_ofReal.mul (m.WW₀_gw v).meas

lemma OW_le {𝒪 : Sm → ℝ} (h1 : ∀ φ, 𝒪 φ ≤ 1) (u : m.Om) : OW v 𝒪 u ≤ m.WW₀ v u := mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (h1 _))

lemma OW_ne {𝒪 : Sm → ℝ} (h1 : ∀ φ, 𝒪 φ ≤ 1) : ∫⁻ u, OW v 𝒪 u ∂m.P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (OW_le h1)).trans (m.WW₀_gw v).int_le)

lemma EP_eq {𝒪 : Sm → ℝ} (h1 : ∀ φ, 𝒪 φ ≤ 1) : ∫⁻ u, OW v 𝒪 u ∂m.P = ENNReal.ofReal (EP v 𝒪 * Zc v) := by
  rw [EP, div_mul_cancel₀ _ (Zc_pos v).ne', ENNReal.ofReal_toReal (OW_ne h1)]

lemma EP_nonneg (𝒪 : Sm → ℝ) : 0 ≤ EP v 𝒪 := div_nonneg ENNReal.toReal_nonneg (Zc_pos v).le

/-- 固定外层噪声时，就是带插入的权。 -/
lemma OW_mrg (hJ : J ≤ m.s.J) {𝒪 : Sm → ℝ} (h0 : ∀ φ, 0 ≤ 𝒪 φ) (u : m.Om) (σ : ((m.lo J ∅).alg (m.bJ J u)).C → Yc) :
    OW v 𝒪 (m.mrg J ∅ σ u) = WO (v.low J ∅) (m.bJ J u) 𝒪 σ := by
  unfold OW WO
  rw [← W0_eq (Ds := ∅) hJ u σ]
  refine (congrArg (fun x => ENNReal.ofReal (𝒪 x) * (v.low J ∅).W0 (m.bJ J u) σ) (m.φ_mrg (Ds := ∅) hJ σ u)).trans ?_
  unfold VB.W0 Tot
  rw [← ENNReal.ofReal_mul (h0 _)]
  congr 1; ring

variable (v J) in
/-- 停止水平低的总质量。 -/
noncomputable def Bdm (p : Pos) (K : ℕ) : ℝ≥0∞ := ∫⁻ u, bdm (v.low J ∅) (m.bJ J u) p K ∂m.P

/-- 对外层噪声积分。 -/
theorem glo_O (hJ : J ≤ m.s.J) (S : SM v) {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) (h0 : ∀ φ, 0 ≤ 𝒪 φ) (h1 : ∀ φ, 𝒪 φ ≤ 1) {So : Finset Blk} {c C θ : ℝ} (I : InsP v 𝒪 So c C θ)
    {p : Pos} (hp : (⟨0, p⟩ : Blk) ∈ So) {K : ℕ} (hK : 2 ≤ K) (hKJ : K ≤ J) (hSo : ∀ x ∈ So, x.lev = 0 ∧ ∀ i, |x.pos i - p i| ≤ (m.s.L : ℤ) ^ K) :
    ENNReal.ofReal (EP v 𝒪 * Zc v) ≤ ENNReal.ofReal (c + C * θ ^ K) * ENNReal.ofReal (Zc v) + Bdm v J p K ∧
    ENNReal.ofReal c * ENNReal.ofReal (Zc v) ≤ ENNReal.ofReal (EP v 𝒪 * Zc v) + (ENNReal.ofReal (C * θ ^ K) * ENNReal.ofReal (Zc v) + ENNReal.ofReal c * Bdm v J p K) := by
  have G := m.WW₀_gw v
  have hz := G.zu_meas (J := J) (Ds := ∅)
  have hZ := G.int_z (Ds := ∅) hJ
  have e1 : ∀ u, ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) = ∫⁻ σ, (v.low J ∅).W0 (m.bJ J u) σ ∂(μC (s := m.lo J ∅) (m.bJ J u)) := fun u => by
    rw [G.zu_eq]; exact lintegral_congr fun σ => (W0_eq hJ u σ).symm
  have e2 : ∫⁻ u, OW v 𝒪 u ∂m.P = ∫⁻ u, ∫⁻ σ, WO (v.low J ∅) (m.bJ J u) 𝒪 σ ∂(μC (s := m.lo J ∅) (m.bJ J u)) ∂m.P := by
    rw [m.lint (Ds := ∅) hJ (OW_meas hO)]
    exact lintegral_congr fun u => lintegral_congr fun σ => OW_mrg hJ h0 u σ
  have key := fun u => fix_O (s := m.lo J ∅) (v := v.low J ∅) (b := m.bJ J u) (S.low J ⟨0, by simp⟩) hO h0 h1 (I.low J ∅) hp hK hKJ hSo
  have mz : ∀ a : ℝ≥0∞, Measurable fun u => a * ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) := fun a => hz.ennreal_ofReal.const_mul a
  have iz : ∀ a : ℝ≥0∞, ∫⁻ u, a * ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) ∂m.P = a * ENNReal.ofReal (Zc v) := fun a => by rw [lintegral_const_mul _ hz.ennreal_ofReal, hZ]
  have mO : Measurable fun u => ∫⁻ σ, WO (v.low J ∅) (m.bJ J u) 𝒪 σ ∂(μC (s := m.lo J ∅) (m.bJ J u)) := by
    have := in_meas (m := m) (J := J) (Ds := ∅) (OW_meas (v := v) hO)
    have e3 : (fun u => ∫⁻ σ, WO (v.low J ∅) (m.bJ J u) 𝒪 σ ∂(μC (s := m.lo J ∅) (m.bJ J u))) = fun u => ∫⁻ σ, OW v 𝒪 (m.mrg J ∅ σ u) ∂(μC (s := m.lo J ∅) (m.bJ J u)) :=
      funext fun u => lintegral_congr fun σ => (OW_mrg hJ h0 u σ).symm
    rw [e3]; exact this
  rw [← EP_eq h1, e2]
  constructor
  · calc _ ≤ ∫⁻ u, (ENNReal.ofReal (c + C * θ ^ K) * ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) + bdm (v.low J ∅) (m.bJ J u) p K) ∂m.P := lintegral_mono fun u => by rw [e1]; exact (key u).1
      _ = _ := by rw [lintegral_add_left (mz _), iz]; rfl
  · calc ENNReal.ofReal c * ENNReal.ofReal (Zc v) = ∫⁻ u, ENNReal.ofReal c * ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) ∂m.P := (iz _).symm
      _ ≤ ∫⁻ u, (∫⁻ σ, WO (v.low J ∅) (m.bJ J u) 𝒪 σ ∂(μC (s := m.lo J ∅) (m.bJ J u)) + (ENNReal.ofReal (C * θ ^ K) * ENNReal.ofReal (zu J ∅ (m.WW₀ v) u) + ENNReal.ofReal c * bdm (v.low J ∅) (m.bJ J u) p K)) ∂m.P :=
          lintegral_mono fun u => by rw [e1]; exact (key u).2
      _ = _ := by rw [lintegral_add_left mO, lintegral_add_left (mz _), iz, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl

/-- 坏块数的期望给出停止水平低的总质量的界。 -/
theorem Bdm_le (hJ : J ≤ m.s.J) (p : Pos) {K : ℕ} (hK : 1 ≤ K) (hKJ : K < J) {A : ℝ}
    (hA : ∫⁻ u, ENNReal.ofReal (Vq (v.low J ∅) (m.bJ J u) (Wu J ∅ (m.WW₀ v) u) p (r1 (m.lo J ∅))) ∂m.P ≤ ENNReal.ofReal A) :
    Bdm v J p K ≤ ENNReal.ofReal (A / ((J : ℝ) - K)) := by
  have hJK : (0 : ℝ) < (J : ℝ) - K := by have : (K : ℝ) < J := by exact_mod_cast hKJ
                                         linarith
  have h1 : ENNReal.ofReal ((J : ℝ) - K) * Bdm v J p K ≤ ENNReal.ofReal A := by
    unfold Bdm
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun u => ?_).trans hA
    rw [zu0_eq hJ u]
    exact bdm_le (s := m.lo J ∅) (v := v.low J ∅) (b := m.bJ J u) p hK hKJ (by
      show m.s.L ^ J ≤ 2 * m.s.L ^ (J + 1)
      have : m.s.L ^ J ≤ m.s.L ^ (J + 1) := Nat.pow_le_pow_right m.s.odd.pos (by omega)
      omega)
  calc Bdm v J p K = (ENNReal.ofReal ((J : ℝ) - K))⁻¹ * (ENNReal.ofReal ((J : ℝ) - K) * Bdm v J p K) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hJK).ne' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal ((J : ℝ) - K))⁻¹ * ENNReal.ofReal A := mul_le_mul_right h1 _
    _ = _ := by rw [← ENNReal.ofReal_inv_of_pos hJK, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **误差的显式形式。** -/
theorem err_O (hJ : J ≤ m.s.J) (S : SM v) {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) (h0 : ∀ φ, 0 ≤ 𝒪 φ) (h1 : ∀ φ, 𝒪 φ ≤ 1) {So : Finset Blk} {c C θ : ℝ} (I : InsP v 𝒪 So c C θ)
    {p : Pos} (hp : (⟨0, p⟩ : Blk) ∈ So) {K : ℕ} (hK : 2 ≤ K) (hKJ : K < J) (hSo : ∀ x ∈ So, x.lev = 0 ∧ ∀ i, |x.pos i - p i| ≤ (m.s.L : ℤ) ^ K) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∫⁻ u, ENNReal.ofReal (Vq (v.low J ∅) (m.bJ J u) (Wu J ∅ (m.WW₀ v) u) p (r1 (m.lo J ∅))) ∂m.P ≤ ENNReal.ofReal (A * Zc v)) :
    |EP v 𝒪 - c| ≤ C * θ ^ K + (1 + c) * (A / ((J : ℝ) - K)) := by
  have hZ := Zc_pos v
  have hJK : (0 : ℝ) < (J : ℝ) - K := by have : (K : ℝ) < J := by exact_mod_cast hKJ
                                         linarith
  have hc := I.c0; have hC := I.C0; have hθ := I.θ0
  have hE := EP_nonneg (v := v) 𝒪
  obtain ⟨g1, g2⟩ := glo_O hJ S hO h0 h1 I hp hK hKJ.le hSo
  have hB := Bdm_le hJ p (by omega : 1 ≤ K) hKJ hA
  set B := A * Zc v / ((J : ℝ) - K) with hBd
  have hB0 : 0 ≤ B := by positivity
  have g3 := g1.trans (add_le_add le_rfl hB)
  have g4 := g2.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hB _)))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hB0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at g3
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at g4
  have e : B = A / ((J : ℝ) - K) * Zc v := by rw [hBd]; ring
  have hD : 0 ≤ A / ((J : ℝ) - K) := by positivity
  rw [e] at g3 g4
  set D := A / ((J : ℝ) - K)
  have k1 : EP v 𝒪 ≤ c + C * θ ^ K + D := by
    refine le_of_mul_le_mul_right ?_ hZ; linarith
  have k2 : c ≤ EP v 𝒪 + (C * θ ^ K + c * D) := by
    refine le_of_mul_le_mul_right ?_ hZ; linarith
  have k3 : 0 ≤ c * D := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **定理 F（局部泛函）。** 参数固定、区域的大小 `ρ₀ → ∞` 时，`𝒪` 的期望趋于引理 15.7 的常数 `c`，一致地对中心附近的位置 `p`。
`c` 与截断（`V0` 在 `|x| > ρ₀/2` 处的取法）无关。 -/
theorem theorem_F {K : ℝ} (hK : 2 ≤ K) {C θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ (m : Md) (v : VB m.s) (η : ℝ) (mw : ℕ) (h : HΔ m.s), Un m v η mw h K → k4' v mw h ≤ K → X₀ ≤ m.s.ρ₀ → (m.s.ρ₀ : ℝ) ^ (0.76 : ℝ) < (m.s.L : ℝ) ^ (m.s.J + 1) →
      ∀ (𝒪 : Sm → ℝ) (So : Finset Blk) (c : ℝ) (p : Pos), Measurable 𝒪 → (∀ φ, 0 ≤ 𝒪 φ) → (∀ φ, 𝒪 φ ≤ 1) → InsP v 𝒪 So c C θ → c ≤ K → (⟨0, p⟩ : Blk) ∈ So →
        (∀ x ∈ So, x.lev = 0 ∧ ∀ i, |x.pos i - p i| ≤ R) → (∀ i, 16 * |p i| ≤ m.s.ρ₀) → |EP v 𝒪 - c| ≤ ε := by
  obtain ⟨X₁, hX₁⟩ := prop_15_15 hK
  have hK0 : 0 < K := by linarith
  -- 停止水平
  obtain ⟨k₀, hk₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).const_mul (|C| + 1)).eventually (gt_mem_nhds (show (|C| + 1) * 0 < ε / 2 by rw [mul_zero]; positivity)) |>.exists_forall_of_atTop
  set k := max k₀ (max 2 R) with hk
  have k1 : (|C| + 1) * θ ^ k < ε / 2 := hk₀ k (le_max_left _ _)
  have k2 : 2 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : R ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + K) * (6 * K) / (ε / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set N := k + n with hN
  refine ⟨max X₁ ((K ^ (N + 1)) ^ 4), fun m v η mw h U hk4 hρ hJt 𝒪 So c p hO h0 h1 I hcK hp hSo hpr => ?_⟩
  obtain ⟨J, hJ, j1, j2, hV⟩ := hX₁ m v η mw h U ((le_max_left _ _).trans hρ) hJt
  have hL := U.hL
  have hL1 := m.s.L1
  -- `J` 足够大
  have hJN : N < J := by
    by_contra hcon
    rw [not_lt] at hcon
    have hK1 : 1 ≤ K ^ (N + 1) := one_le_pow₀ (by linarith)
    have a1 : (m.s.L : ℝ) ^ (J + 1) ≤ K ^ (N + 1) := (pow_le_pow_left₀ (by linarith) hL _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have a2 : K ^ (N + 1) ≤ (m.s.ρ₀ : ℝ) ^ (0.3 : ℝ) := by
      calc K ^ (N + 1) = (K ^ (N + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (K ^ (N + 1)) ^ ((4 : ℝ) * 0.3) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
        _ = ((K ^ (N + 1)) ^ 4) ^ (0.3 : ℝ) := by rw [Real.rpow_mul (by linarith)]; congr 1; exact_mod_cast Real.rpow_natCast (K ^ (N + 1)) 4
        _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hρ) (by norm_num)
    linarith
  have hk40 := k4_nonneg (v := v) (mw := mw) h
  have hR : ∀ x ∈ So, x.lev = 0 ∧ ∀ i, |x.pos i - p i| ≤ (m.s.L : ℤ) ^ k := fun x hx => ⟨(hSo x hx).1, fun i => ((hSo x hx).2 i).trans (by
    have b1 : R ≤ m.s.L ^ k := k3.trans ((Nat.lt_pow_self (by have := m.s.large; omega)).le)
    exact_mod_cast b1)⟩
  have h2 := err_O hJ U.sm hO h0 h1 I hp k2 (by omega) hR (by positivity : 0 ≤ 6 * k4' v mw h) (hV p hpr)
  refine h2.trans ?_
  have hc := I.c0; have hC := I.C0
  have c1 : C * θ ^ k ≤ (|C| + 1) * θ ^ k := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  have hJk : (n : ℝ) ≤ (J : ℝ) - k := by
    have : (N : ℝ) ≤ J := by exact_mod_cast hJN.le
    rw [hN] at this; push_cast at this; linarith
  have c2 : (1 + c) * (6 * k4' v mw h / ((J : ℝ) - k)) ≤ ε / 2 := by
    calc _ ≤ (1 + K) * (6 * K / n) := by
          have : 6 * k4' v mw h / ((J : ℝ) - k) ≤ 6 * K / n := div_le_div₀ (by positivity) (by linarith) hn0 hJk
          have h5 : 0 ≤ 6 * k4' v mw h / ((J : ℝ) - k) := div_nonneg (by positivity) (by linarith)
          exact mul_le_mul (by linarith) this h5 (by linarith)
      _ = (1 + K) * (6 * K) / n := by ring
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hn0]
          rw [div_lt_iff₀ (by positivity)] at hn
          linarith
  linarith

end

end Md

end FC

end Flow

end ConformalPhi4
