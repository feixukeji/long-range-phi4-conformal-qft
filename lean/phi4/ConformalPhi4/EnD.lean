/-
命题 15.10：竞争者与原来的场的自由能之差，逐点的界。
-/
import ConformalPhi4.EnReg

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} (b : Sm) {K : SD.Cut s} (H : EH v K)

/-- 竞争者的揭示规则。 -/
noncomputable abbrev St (b : Sm) (K : SD.Cut s) : Strat (s.alg b).C := (SD.cpt K b).strat

/-- 区域的条件：中心是整点，区域在 `𝖰` 中。 -/
structure Rgn (K : SD.Cut s) (z : Pos) (ρ : ℕ) : Prop where
  hz : ∀ k, K.z k = z k
  hρ : K.r₂ + 6 * (s.L : ℝ) ^ (s.J + 1) ≤ ρ
  hQ : ∀ k, 2 * (|z k| + ρ + 1) ≤ s.ρ₀

variable {z : Pos} {ρ : ℕ} (R : Rgn K z ρ) {σ : (s.alg b).C → Yc}

/-- 场被改变的终块。 -/
noncomputable def T1 (b : Sm) (K : SD.Cut s) (z : Pos) (ρ : ℕ) (σ : (s.alg b).C → Yc) : Finset Blk := (fin' (St b K) σ).filter (InR s.L z ρ)

include R in
/-- 区域之外的终块上场不变。 -/
lemma far {Q : Blk} (hQ : Q ∈ fin' (St b K) σ) (h : Q ∉ T1 b K z ρ σ) {x : E3} (hx : x ∈ Cq s.L Q) :
    K.r₂ + 3 * (s.L : ℝ) ^ (s.J + 1) < ‖x - K.z‖ := by
  by_contra h1; push Not at h1
  refine h (Finset.mem_filter.2 ⟨hQ, fun k => ?_⟩)
  have hL := s.L1
  have h2 := hx k
  have h3 := (norm_le_pi_norm (x - K.z) k).trans h1
  rw [Pi.sub_apply, Real.norm_eq_abs, R.hz k] at h3
  have h4 : (s.L : ℝ) ^ Q.lev ≤ (s.L : ℝ) ^ (s.J + 1) := pow_le_pow_right₀ hL.le (by have := (mem_fin'.1 hQ).1; show Q.lev ≤ s.J + 1; exact this.trans (Nat.le_succ _))
  have h5 := abs_sub_le (ctr s.L Q k : ℝ) (x k) (z k)
  rw [abs_sub_comm (ctr s.L Q k : ℝ) (x k)] at h5
  have h6 := R.hρ
  have h7 : (0 : ℝ) < (s.L : ℝ) ^ (s.J + 1) := by have := s.L0; positivity
  have : |(ctr s.L Q k : ℝ) - z k| ≤ ρ := by linarith
  exact_mod_cast this

include R in
lemma far_p {Q : Blk} (hQ : Q ∈ fin' (St b K) σ) (h : Q ∉ T1 b K z ρ σ) :
    (fld v.P s.L s.odd).p Q ((SD.cpt K b).Phi' (St b K) σ - (SD.cpt K b).Phi (St b K) σ) = 0 := by
  refine pn_zero s.odd.pos (U := {x : E3 | K.r₂ + 3 * (s.L : ℝ) ^ (s.J + 1) < ‖x - K.z‖}) (isOpen_lt continuous_const (by fun_prop)) (fun y hy => (SD.cpt K b).Phi'_out hy) fun x hx => far b R hQ h hx

lemma Vv_nice (x : Blk) : (fld v.P s.L s.odd).Nice {x} (v.B.Vv v.V0 x) := by
  unfold Bulk.Vv; split_ifs
  · exact v.V0n x
  · exact v.B.nice_V x

include R in
/-- 势能之差只来自区域中的终块。 -/
lemma V_sum : ∑ Q ∈ fin' (St b K) σ, v.B.Vv v.V0 Q ((SD.cpt K b).Phi' (St b K) σ) - ∑ Q ∈ fin' (St b K) σ, v.B.Vv v.V0 Q ((SD.cpt K b).Phi (St b K) σ) =
    ∑ Q ∈ T1 b K z ρ σ, (v.B.Vv v.V0 Q ((SD.cpt K b).Phi' (St b K) σ) - v.B.Vv v.V0 Q ((SD.cpt K b).Phi (St b K) σ)) := by
  rw [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun Q hQ h => ?_
  rw [(Vv_nice (v := v) Q).loc _ _ fun x hx => by rw [Finset.mem_singleton.1 hx]; exact far_p b R hQ h, sub_self]

include R H in
/-- `j_Y` 之差。 -/
lemma j_sum : ∑ Y ∈ (fin' (St b K) σ).powerset, v.B.jY (Ωf (St b K) σ) v.V0 s.J Y ((SD.cpt K b).Phi' (St b K) σ) -
    ∑ Y ∈ (fin' (St b K) σ).powerset, v.B.jY (Ωf (St b K) σ) v.V0 s.J Y ((SD.cpt K b).Phi (St b K) σ) ≤ 12 * v.β * (T1 b K z ρ σ).card := by
  obtain ⟨_, p2, p3, p4, p5⟩ := v.p155 b (St b K) σ
  set F := fin' (St b K) σ with hF
  set P := (SD.cpt K b).Phi (St b K) σ
  set P' := (SD.cpt K b).Phi' (St b K) σ
  have r1 := reg_Phi b H (S := St b K) rfl (σ := σ)
  have r2 := reg_Phi' b H (S := St b K) rfl (σ := σ)
  have rm : ∀ {φ : Sm} {Y : Finset Blk}, Y ⊆ F → v.B.Reg v.C₁ F φ → v.B.Reg v.C₁ Y φ := fun h h' Q hQ => h' Q (h hQ)
  have hv : ∀ {φ : Sm} {Y : Finset Blk}, Y ⊆ F → v.B.Reg v.C₁ F φ → |v.B.jY (Ωf (St b K) σ) v.V0 s.J Y φ| ≤ Bulk.bY v.β v.ρρ Y := fun {φ Y} h h' => by
    have h1 := (p4 Y h φ (rm h h') 0 fun x _ => by rw [map_zero]; exact zero_le_one).2
    have h2 := (Jet.norm_le_J _ _).trans h1
    simpa [Complex.norm_real] using h2
  have hβ := v.se.β_nonneg
  have hb : ∀ Y, 0 ≤ Bulk.bY v.β v.ρρ Y := fun Y => by
    have := v.se.ρ1
    unfold Bulk.bY; have : 0 < v.ρρ := by linarith
    positivity
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ Y ∈ F.powerset, v.B.jY (Ωf (St b K) σ) v.V0 s.J Y P' - v.B.jY (Ωf (St b K) σ) v.V0 s.J Y P ≤
      ∑ x ∈ T1 b K z ρ σ, if Conn (Tch s.L) Y ∧ x ∈ Y then 2 * Bulk.bY v.β v.ρρ Y else 0 := fun Y hY => by
    have hY' := Finset.mem_powerset.1 hY
    have h0 : 0 ≤ ∑ x ∈ T1 b K z ρ σ, if Conn (Tch s.L) Y ∧ x ∈ Y then 2 * Bulk.bY v.β v.ρρ Y else 0 :=
      Finset.sum_nonneg fun x _ => by split_ifs <;> [exact mul_nonneg zero_le_two (hb Y); exact le_rfl]
    by_cases hc : Conn (Tch s.L) Y
    · by_cases ht : ∃ x ∈ T1 b K z ρ σ, x ∈ Y
      · obtain ⟨x, hx, hxY⟩ := ht
        refine le_trans ?_ (Finset.single_le_sum (f := fun x => if Conn (Tch s.L) Y ∧ x ∈ Y then 2 * Bulk.bY v.β v.ρρ Y else 0)
          (fun x _ => by split_ifs <;> [exact mul_nonneg zero_le_two (hb Y); exact le_rfl]) hx)
        rw [if_pos ⟨hc, hxY⟩]
        have a1 := abs_le.1 (hv hY' r1); have a2 := abs_le.1 (hv hY' r2)
        linarith [a1.1, a2.2]
      · push Not at ht
        rw [p2 Y P' P fun x hx => far_p b R (hY' hx) fun h => ht x h hx, sub_self]; exact h0
    · rw [p3 Y hY' P' (rm hY' r2) fun h => hc h.1, p3 Y hY' P (rm hY' r1) fun h => hc h.1, sub_self]; exact h0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (12 * v.β) fun x hx => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm]))
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have h2 := p5 x
  rw [Finset.filter_filter] at h2
  linarith

/-! ### 各块的能量 -/

lemma en_ml_zero {Δ : ℝ} {L : ℕ} {a φ : Sm} {Q : Blk} (h : ∀ x ∈ Qh L Q, (a : E3 → ℝ) x = 0) : en Δ L (ml a φ) Q = 0 := by
  have h1 : ∫ x in Qh L Q, (ml a φ : E3 → ℝ) x ^ 4 = ∫ _x in Qh L Q, (0 : ℝ) := setIntegral_congr_fun (Qh_meas Q) fun x hx => by
    show ((a : E3 → ℝ) x * (φ : E3 → ℝ) x) ^ 4 = 0
    rw [h x hx]; ring
  rw [en, h1, integral_zero, mul_zero]

lemma ct4 (φ : Sm) : Continuous fun x : E3 => (φ : E3 → ℝ) x ^ 4 := (sm_cont φ).pow 4

lemma en_mono {Δ : ℝ} {L : ℕ} {φ ψ : Sm} {Q : Blk} (h : ∀ x ∈ Qh L Q, |(φ : E3 → ℝ) x| ≤ |(ψ : E3 → ℝ) x|) : en Δ L φ Q ≤ en Δ L ψ Q := by
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (int_Qh Q (ct4 φ)) (int_Qh Q (ct4 ψ)) (Qh_meas Q) fun x hx => ?_) (by positivity)
  have := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 4
  rwa [← abs_pow, ← abs_pow, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at this

/-- 块的体积换成单位。 -/
lemma en_add {Δ : ℝ} {L : ℕ} (hL : 0 < L) {φ ψ : Sm} {Q : Blk} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Qh L Q, |(φ : E3 → ℝ) x| ≤ |(ψ : E3 → ℝ) x| + c * ((L : ℝ) ^ Q.lev) ^ (-Δ)) : en Δ L φ Q ≤ 8 * en Δ L ψ Q + 8 * c ^ 4 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hu : (0 : ℝ) < (L : ℝ) ^ Q.lev := pow_pos hL' _
  set u := (L : ℝ) ^ Q.lev with hu'
  set e := c * u ^ (-Δ) with he
  have he0 : 0 ≤ e := by positivity
  have h1 : ∫ x in Qh L Q, (φ : E3 → ℝ) x ^ 4 ≤ ∫ x in Qh L Q, (8 * (ψ : E3 → ℝ) x ^ 4 + 8 * e ^ 4) := by
    refine setIntegral_mono_on (int_Qh Q (ct4 φ)) (int_Qh Q (((ct4 ψ).const_mul _).add continuous_const)) (Qh_meas Q) fun x hx => ?_
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 4
    rw [← abs_pow, abs_of_nonneg (by positivity)] at h2
    have h3 : (|(ψ : E3 → ℝ) x| + e) ^ 4 ≤ 8 * |(ψ : E3 → ℝ) x| ^ 4 + 8 * e ^ 4 := by
      set r := |(ψ : E3 → ℝ) x|
      nlinarith [sq_nonneg (r - e), sq_nonneg (r + e), sq_nonneg (r ^ 2 - e ^ 2), mul_nonneg (sq_nonneg (r - e)) (sq_nonneg (r + e)), sq_nonneg (r * r - 2 * r * e + e * e),
        mul_nonneg (sq_nonneg (r - e)) (sq_nonneg (r - e)), mul_nonneg (sq_nonneg (r - e)) (sq_nonneg r), mul_nonneg (sq_nonneg (r - e)) (sq_nonneg e)]
    have h4 : |(ψ : E3 → ℝ) x| ^ 4 = (ψ : E3 → ℝ) x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h4] at h3
    linarith
  have hi : IntegrableOn (fun x : E3 => 8 * (ψ : E3 → ℝ) x ^ 4) (Qh L Q) volume := int_Qh Q ((ct4 ψ).const_mul _)
  have hvol : (volume : Measure E3).real (Qh L Q) = u ^ 3 := by
    rw [Measure.real, FC.Qh_vol hL, ENNReal.toReal_ofReal (by positivity)]
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict (Qh L Q)) := ⟨by rw [Measure.restrict_apply_univ, FC.Qh_vol hL]; exact ENNReal.ofReal_lt_top⟩
  rw [integral_add hi (integrable_const _), integral_const_mul, setIntegral_const, hvol, smul_eq_mul] at h1
  have h4 : u ^ (4 * Δ - 3) * (u ^ 3 * (8 * e ^ 4)) = 8 * c ^ 4 := by
    have a1 : e ^ 4 = c ^ 4 * u ^ (-(4 * Δ)) := by
      rw [he, mul_pow, ← Real.rpow_natCast (u ^ (-Δ)), ← Real.rpow_mul hu.le]; congr 2; push_cast; ring
    have a2 : u ^ (4 * Δ - 3) * u ^ 3 = u ^ (4 * Δ) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_add hu]; congr 1; push_cast; ring
    have a3 : u ^ (4 * Δ) * u ^ (-(4 * Δ)) = 1 := by rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
    calc _ = 8 * c ^ 4 * ((u ^ (4 * Δ - 3) * u ^ 3) * u ^ (-(4 * Δ))) := by rw [a1]; ring
      _ = _ := by rw [a2, a3, mul_one]
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ u ^ (4 * Δ - 3))
  unfold en
  rw [← hu']
  linarith

lemma en_sum0 {Δ : ℝ} {L : ℕ} (hL : 0 < L) {F : Finset Blk} (h : ∀ Q ∈ F, Q.lev = 0) (φ : Sm) : ∑ Q ∈ F, en Δ L φ Q = ∫ x in ⋃ Q ∈ F, Qh L Q, (φ : E3 → ℝ) x ^ 4 := by
  rw [integral_biUnion_finset F (fun Q _ => Qh_meas Q) (fun Q hQ Q' hQ' hne => Qh_disj (by rw [h Q hQ, h Q' hQ']) hL hne) fun Q _ => int_Qh Q (ct4 φ)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [en, h Q hQ, pow_zero, Real.one_rpow, one_mul]

/-! ### 逐点的能量不等式 -/

/-- 不正则的胞腔在水平 0 处的余项。 -/
noncomputable def U1 (b : Sm) (K : SD.Cut s) (σ : (s.alg b).C → Yc) : ℝ :=
  ∑ c ∈ Ef (St b K) σ, if (SD.cpt K b).Rg c.1 then K.w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * s.D.om s.L (s.N + 2) c.1 (σ c).1 ^ 4 else 0

/-- 大的备用噪声。 -/
noncomputable def U2 (b : Sm) (K : SD.Cut s) (z : Pos) (ρ : ℕ) (σ : (s.alg b).C → Yc) : ℝ :=
  ∑ c ∈ (Ef (St b K) σ).filter (fun c => InR s.L z (ρ + 2 * s.L ^ (s.J + 1)) c.1), if s.ϱ < s.D.om s.L (s.N + 2) c.1 (σ c).2 then s.D.om s.L (s.N + 2) c.1 (σ c).2 ^ 6 else 0

/-- 最粗的场在水平 0 处的余项。 -/
noncomputable def U3 (b : Sm) (K : SD.Cut s) : ℝ := ∑ P ∈ s.Cs, if (SD.cpt K b).FQ P ≠ 0 then (((s.L : ℝ) ^ s.J) ^ 7)⁻¹ * s.bQ b P ^ 4 else 0

/-- (15.15)、(15.17) 前的常数。 -/
noncomputable def c4 (s : SD) : ℝ := C4 (CZ (n1 s.D.ρ) (SD.Ce s.N) s.L s.N) s.L

/-- 每块的常数。 -/
noncomputable def c3 (v : VB s) : ℝ := 12 * v.β + 16 * v.A₀ * c1 s ^ 4 + 2 * v.A₀ + (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀) + 2 * v.A₀ * (c4 s * s.ϱ ^ 4)

variable (v) in
lemma A0_nonneg : 0 ≤ v.A₀ := (v.good 0).A_nonneg

lemma c4_nonneg : 0 ≤ c4 s := by
  unfold c4 C4; have := s.L0; positivity

include H in
/-- 水平 `≥ 1` 的终块。 -/
lemma lev1_diff {Q : Blk} (hQ : Q ∈ fin' (St b K) σ) (hk : 1 ≤ Q.lev) :
    v.B.Vv v.V0 Q ((SD.cpt K b).Phi' (St b K) σ) + v.g₀ / 2 * en s.D.Δ s.L ((SD.cpt K b).Phi (St b K) σ) Q ≤ v.B.Vv v.V0 Q ((SD.cpt K b).Phi (St b K) σ) +
      16 * v.A₀ * en s.D.Δ s.L (ml K.a ((SD.cpt K b).Phi (St b K) σ)) Q + (16 * v.A₀ * c1 s ^ 4 + 2 * v.A₀ + (v.A₀ ^ 2 / (2 * v.g₀) + v.A₀)) := by
  have h1 := V_up (P := v.P) s.odd v.g0 (v.good Q.lev) Q ((SD.cpt K b).Phi' (St b K) σ)
  have h2 := V_lo (P := v.P) s.odd v.g0 (v.good Q.lev) Q ((SD.cpt K b).Phi (St b K) σ)
  rw [v.dφ, ← v.Veq] at h1 h2
  have h3 : en s.D.Δ s.L ((SD.cpt K b).Phi' (St b K) σ) Q ≤ 8 * en s.D.Δ s.L (ml K.a ((SD.cpt K b).Phi (St b K) σ)) Q + 8 * c1 s ^ 4 :=
    en_add s.odd.pos (c1_nonneg b (K := K)) fun x hx => by
      have := Phi'_s b H (S := St b K) rfl (mem_fin'.1 hQ).2 hk (Qh_Cq Q hx)
      refine this.trans (le_of_eq ?_)
      congr 1; exact (abs_mul _ _).symm
  have h4 := mul_le_mul_of_nonneg_left h3 (by have := A0_nonneg v; positivity : 0 ≤ 2 * v.A₀)
  have e : ∀ φ, v.B.Vv v.V0 Q φ = v.B.V Q φ := fun φ => by rw [Bulk.Vv, if_neg (by omega)]
  rw [e, e]; linarith

include R in
/-- 区域中的单位块上，势能是体的势能。 -/
lemma lev0_V {Q : Blk} (hQ : Q ∈ T1 b K z ρ σ) (hk : Q.lev = 0) (φ : Sm) : v.B.Vv v.V0 Q φ = v.B.V Q φ := by
  rw [Bulk.Vv, if_pos hk, v.V00 Q hk fun k => ?_]
  have h1 := (Finset.mem_filter.1 hQ).2 k
  have h2 := R.hQ k
  have h3 : ctr s.L Q k = Q.pos k := by simp [ctr, hk]
  rw [h3] at h1
  have := abs_sub_abs_le_abs_sub (Q.pos k) (z k)
  linarith

include R in
/-- 水平 0 的块上竞争者的能量。 -/
lemma lev0_en (F : Finset Blk) (hF : F = (T1 b K z ρ σ).filter fun Q => Q.lev = 0) : ∑ Q ∈ F, en s.D.Δ s.L ((SD.cpt K b).Phi' (St b K) σ) Q ≤
    64 * ∑ Q ∈ F, en s.D.Δ s.L (ml K.a ((SD.cpt K b).Phi (St b K) σ)) Q + c4 s * (s.ϱ ^ 4 * F.card + U1 b K σ + U2 b K z ρ σ + U3 b K) := by
  have hF0 : ∀ Q ∈ F, Q.lev = 0 := fun Q hQ => by rw [hF] at hQ; exact (Finset.mem_filter.1 hQ).2
  have hFR : ∀ Q ∈ F, InR s.L z ρ Q := fun Q hQ => by rw [hF] at hQ; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hQ).1).2
  have hL := s.L1
  have hϱ := s.ϱ1
  rw [en_sum0 s.odd.pos hF0, en_sum0 s.odd.pos hF0]
  set Y := ⋃ Q ∈ F, Qh s.L Q with hY
  have hYm : MeasurableSet Y := Finset.measurableSet_biUnion _ fun Q _ => Qh_meas Q
  have hv : volume Y ≤ F.card := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun Q hQ => ?_).trans (by rw [nsmul_eq_mul, mul_one])
    rw [FC.Qh_vol s.odd.pos, hF0 Q hQ]; simp
  have hv' : volume Y ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hv
  have hi : ∀ φ : Sm, IntegrableOn (fun x : E3 => (φ : E3 → ℝ) x ^ 4) Y volume := fun φ =>
    (integrableOn_finset_iUnion).2 fun Q _ => int_Qh Q (ct4 φ)
  have h1 := (SD.ok K b).zero_L4 (S := St b K) (σ := σ) hYm hv' (hi (ml K.a ((SD.cpt K b).Phi (St b K) σ))) (hi _)
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ c4_nonneg))
  have a1 : (volume Y).toReal ≤ F.card := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hv
    simpa using this
  have a2 : ∑ c ∈ near (St b K) σ Y, (if (SD.cpt K b).Rg c.1 then K.w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * s.D.om s.L (s.N + 2) c.1 (σ c).1 ^ 4 else 0) ≤ U1 b K σ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => by split_ifs <;> positivity
  have a3 : ∑ c ∈ near (St b K) σ Y, (if s.ϱ < s.D.om s.L (s.N + 2) c.1 (σ c).2 then s.D.om s.L (s.N + 2) c.1 (σ c).2 ^ 6 else 0) ≤ U2 b K z ρ σ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => by split_ifs <;> positivity
    obtain ⟨hc1, x, hx1, hx2⟩ := Finset.mem_filter.1 hc
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.1 hx2
    refine Finset.mem_filter.2 ⟨hc1, fun k => ?_⟩
    have b1 := (hx1 k).trans ((SD.ok K b).Sq_r c.1)
    have b2 := Qh_dist hxQ k
    rw [hF0 Q hQ, pow_zero] at b2
    have b3 : |(ctr s.L Q k : ℝ) - z k| ≤ ρ := by exact_mod_cast hFR Q hQ k
    have b4 : ((s.r : ℝ) + 1 / 2) * (s.L : ℝ) ^ c.1.lev ≤ (s.L : ℝ) ^ (s.J + 1) := by
      have c1 : (2 * s.r + 4 : ℝ) ≤ s.L := by exact_mod_cast (s.alg b).r_le
      have c2 : (s.L : ℝ) ^ (c.1.lev + 1) ≤ (s.L : ℝ) ^ (s.J + 1) := pow_le_pow_right₀ hL.le (by have := (s.mem_Cl.1 c.2).1; omega)
      have c3 : (0 : ℝ) < (s.L : ℝ) ^ c.1.lev := by have := s.L0; positivity
      rw [pow_succ] at c2
      nlinarith
    have b5 : (1 : ℝ) ≤ (s.L : ℝ) ^ (s.J + 1) := one_le_pow₀ hL.le
    have b1' : |x k - (ctr s.L c.1 k : ℝ)| ≤ (s.L : ℝ) ^ (s.J + 1) := b1.trans b4
    have b6 : |(ctr s.L c.1 k : ℝ) - z k| ≤ ρ + 2 * (s.L : ℝ) ^ (s.J + 1) := by
      rw [abs_le] at b1' b2 b3 ⊢; constructor <;> linarith [b1'.1, b1'.2, b2.1, b2.2, b3.1, b3.2]
    exact_mod_cast b6
  have a4 : ∑ P ∈ nearP (s.sta b) Y, (if (SD.cpt K b).FQ P ≠ 0 then (((s.L : ℝ) ^ s.J) ^ 7)⁻¹ * s.bQ b P ^ 4 else 0) ≤ U3 b K :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by split_ifs <;> positivity
  have a5 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ s.ϱ ^ 4)
  exact add_le_add (add_le_add (add_le_add a5 a2) a3) a4

/-- 噪声在好的集合中。 -/
def Dok (b : Sm) (σ : (s.alg b).C → Yc) : Prop := ∀ c, (σ c).1 ∈ (s.D.GG s.L c.1).Dom ∧ (σ c).2 ∈ (s.D.GG s.L c.1).Dom

/-- 过渡区中的终块。 -/
noncomputable def Tr (b : Sm) (K : SD.Cut s) (z : Pos) (ρ : ℕ) (σ : (s.alg b).C → Yc) : Finset Blk := (T1 b K z ρ σ).filter fun Q => ¬ ∀ x ∈ Qh s.L Q, (K.a : E3 → ℝ) x = 0

include R H in
/-- **竞争者的自由能，逐点的界。** -/
theorem Fdiff (hσ : Dok b σ) : Fr (v.W0 b) (Ef (St b K) σ) ((St b K).om' σ) + v.g₀ / 2 * ∑ Q ∈ T1 b K z ρ σ, en s.D.Δ s.L ((SD.cpt K b).Phi (St b K) σ) Q ≤
    Fr (v.W0 b) (Ef (St b K) σ) σ + 128 * v.A₀ * ∑ Q ∈ Tr b K z ρ σ, en s.D.Δ s.L ((SD.cpt K b).Phi (St b K) σ) Q +
      c3 v * (T1 b K z ρ σ).card + 2 * v.A₀ * c4 s * (U1 b K σ + U2 b K z ρ σ + U3 b K) := by
  have hS : (St b K).nxt = (s.alg b).nxt := rfl
  set Φ := (SD.cpt K b).Phi (St b K) σ with hΦ
  set Φ' := (SD.cpt K b).Phi' (St b K) σ with hΦ'
  have hA := A0_nonneg v
  have e1 : b + ∑ c ∈ Ef (St b K) σ, s.D.Ic s.L c.1 (σ c).1 = Φ := rfl
  have e2 : b + ∑ c ∈ Ef (St b K) σ, s.D.Ic s.L c.1 ((St b K).om' σ c).1 = Φ' := (SD.cpt K b).compet_field (SD.cpt K b).strat_comp hσ
  obtain ⟨p1, _, _, _, _⟩ := v.p155 b (St b K) σ
  obtain ⟨q1, q2⟩ := p1 Φ (reg_Phi b H hS)
  obtain ⟨q3, q4⟩ := p1 Φ' (reg_Phi' b H hS)
  have f1 := v.Fr_val b hS σ σ (by rw [e1]; exact q1)
  have f2 := v.Fr_val b hS σ ((St b K).om' σ) (by rw [e2]; exact q3)
  rw [e1, q2] at f1
  rw [e2, q4] at f2
  have f3 := V_sum (v := v) b R (σ := σ)
  have f4 := j_sum b H R (σ := σ)
  rw [← hΦ, ← hΦ'] at f3 f4
  -- 按水平分开
  set F := (T1 b K z ρ σ).filter fun Q => Q.lev = 0 with hF
  set G := (T1 b K z ρ σ).filter fun Q => ¬ Q.lev = 0 with hG
  have sp : ∀ f : Blk → ℝ, ∑ Q ∈ T1 b K z ρ σ, f Q = ∑ Q ∈ F, f Q + ∑ Q ∈ G, f Q := fun f => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcard : ((T1 b K z ρ σ).card : ℝ) = F.card + G.card := by exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T1 b K z ρ σ) fun Q : Blk => Q.lev = 0).symm
  -- 过渡区
  have t1 : ∑ Q ∈ T1 b K z ρ σ, en s.D.Δ s.L (ml K.a Φ) Q ≤ ∑ Q ∈ Tr b K z ρ σ, en s.D.Δ s.L Φ Q := by
    rw [Tr, ← Finset.sum_filter_add_sum_filter_not (T1 b K z ρ σ) (fun Q => ∀ x ∈ Qh s.L Q, (K.a : E3 → ℝ) x = 0)]
    rw [Finset.sum_eq_zero fun Q hQ => en_ml_zero (Finset.mem_filter.1 hQ).2, zero_add]
    refine Finset.sum_le_sum fun Q _ => en_mono fun x _ => ?_
    show |(K.a : E3 → ℝ) x * (Φ : E3 → ℝ) x| ≤ _
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ((SD.ok K b).a_le x)
  -- 水平 `≥ 1`
  set c₀ := v.A₀ ^ 2 / (2 * v.g₀) + v.A₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by have := v.g0; positivity
  have u1 : ∑ Q ∈ G, (v.B.Vv v.V0 Q Φ' - v.B.Vv v.V0 Q Φ) ≤ 16 * v.A₀ * ∑ Q ∈ G, en s.D.Δ s.L (ml K.a Φ) Q - v.g₀ / 2 * ∑ Q ∈ G, en s.D.Δ s.L Φ Q +
      (16 * v.A₀ * c1 s ^ 4 + 2 * v.A₀ + c₀) * G.card := by
    have h1 : ∀ Q ∈ G, v.B.Vv v.V0 Q Φ' - v.B.Vv v.V0 Q Φ ≤ 16 * v.A₀ * en s.D.Δ s.L (ml K.a Φ) Q - v.g₀ / 2 * en s.D.Δ s.L Φ Q + (16 * v.A₀ * c1 s ^ 4 + 2 * v.A₀ + c₀) := fun Q hQ => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hQ
      have := lev1_diff b H (σ := σ) (Finset.mem_filter.1 h2).1 (Nat.one_le_iff_ne_zero.2 h3)
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  -- 水平 0
  have u2 : ∑ Q ∈ F, (v.B.Vv v.V0 Q Φ' - v.B.Vv v.V0 Q Φ) ≤ 2 * v.A₀ * ∑ Q ∈ F, en s.D.Δ s.L Φ' Q - v.g₀ / 2 * ∑ Q ∈ F, en s.D.Δ s.L Φ Q + (2 * v.A₀ + c₀) * F.card := by
    have h1 : ∀ Q ∈ F, v.B.Vv v.V0 Q Φ' - v.B.Vv v.V0 Q Φ ≤ 2 * v.A₀ * en s.D.Δ s.L Φ' Q - v.g₀ / 2 * en s.D.Δ s.L Φ Q + (2 * v.A₀ + c₀) := fun Q hQ => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hQ
      rw [lev0_V (v := v) b R h2 h3, lev0_V (v := v) b R h2 h3]
      have h4 := V_up (P := v.P) s.odd v.g0 (v.good Q.lev) Q Φ'
      have h5 := V_lo (P := v.P) s.odd v.g0 (v.good Q.lev) Q Φ
      rw [v.dφ, ← v.Veq] at h4 h5
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have u3 := lev0_en b R (σ := σ) F hF
  rw [← hΦ, ← hΦ'] at u3
  have u4 := mul_le_mul_of_nonneg_left u3 (by positivity : 0 ≤ 2 * v.A₀)
  have u5 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 128 * v.A₀)
  rw [sp] at u5
  have u6 : 0 ≤ ∑ Q ∈ G, en s.D.Δ s.L (ml K.a Φ) Q := Finset.sum_nonneg fun Q _ => en_nonneg _ _
  have u7 := mul_nonneg hA u6
  have hF0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hG0 : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
  have w1 : 0 ≤ 2 * v.A₀ * (c4 s * s.ϱ ^ 4) * G.card := by have := c4_nonneg (s := s); positivity
  have w2 : 0 ≤ 16 * v.A₀ * c1 s ^ 4 * F.card := by positivity
  rw [f1, f2, sp (fun Q => en s.D.Δ s.L Φ Q)]
  rw [sp] at f3
  rw [hcard] at f4 ⊢
  rw [c3, ← hc₀]
  linarith

end

end FC

end Flow

end ConformalPhi4
