/-
引理 15.12：条件配分函数在 `Φ` 与 `Φ + λ s` 处之比。
-/
import ConformalPhi4.ShF2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 四次多项式的差。 -/
lemma quart_lip {A g m r e M δ : ℝ} (hA : 0 ≤ A) (hg0 : 0 ≤ g) (hg : g ≤ A) (hm : |m| ≤ A) (hr : |r| ≤ M) (he : |e| ≤ δ) (hδ : δ ≤ 1) :
    |(g * (r + e) ^ 4 + m * (r + e) ^ 2) - (g * r ^ 4 + m * r ^ 2)| ≤ 20 * A * (1 + M) ^ 3 * δ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hr
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans he
  have e1 : (g * (r + e) ^ 4 + m * (r + e) ^ 2) - (g * r ^ 4 + m * r ^ 2) = g * (e * (4 * r ^ 3 + 6 * r ^ 2 * e + 4 * r * e ^ 2 + e ^ 3)) + m * (e * (2 * r + e)) := by ring
  have he1 : |e| ≤ 1 := he.trans hδ
  have a0 := abs_nonneg r; have a1 := abs_nonneg e
  have h1 : |4 * r ^ 3 + 6 * r ^ 2 * e + 4 * r * e ^ 2 + e ^ 3| ≤ 15 * (1 + M) ^ 3 := by
    have k1 : |4 * r ^ 3 + 6 * r ^ 2 * e + 4 * r * e ^ 2 + e ^ 3| ≤ 4 * |r| ^ 3 + 6 * |r| ^ 2 * |e| + 4 * |r| * |e| ^ 2 + |e| ^ 3 := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
        simp [abs_mul, abs_pow]
    have k2 : 4 * |r| ^ 3 + 6 * |r| ^ 2 * |e| + 4 * |r| * |e| ^ 2 + |e| ^ 3 ≤ 4 * (1 + M) ^ 3 + 6 * (1 + M) ^ 2 * 1 + 4 * (1 + M) * 1 ^ 2 + 1 ^ 3 := by
      have : |r| ≤ 1 + M := by linarith
      gcongr
    have k3 : (1 + M) ^ 2 ≤ (1 + M) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have k4 : (1 + M) ≤ (1 + M) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have k5 : 1 ≤ (1 + M) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have h2 : |2 * r + e| ≤ 3 * (1 + M) ^ 3 := by
    have k4 : (1 + M) ≤ (1 + M) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have : |2 * r + e| ≤ 2 * |r| + |e| := (abs_add_le _ _).trans (by simp [abs_mul])
    linarith
  rw [e1]
  have hP : 0 ≤ (1 + M) ^ 3 := by positivity
  have h3 : |g * (e * (4 * r ^ 3 + 6 * r ^ 2 * e + 4 * r * e ^ 2 + e ^ 3))| ≤ A * (δ * (15 * (1 + M) ^ 3)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hg0]; gcongr
  have h4 : |m * (e * (2 * r + e))| ≤ A * (δ * (3 * (1 + M) ^ 3)) := by
    rw [abs_mul, abs_mul]; gcongr
  have h5 : 0 ≤ A * (δ * (1 + M) ^ 3) := by positivity
  exact (abs_add_le _ _).trans ((add_le_add h3 h4).trans (by linarith))

section

variable {P : CPar} {L : ℕ} {g₀ A₀ g μ c : ℝ}

lemma evj_bd (hL : Odd L) {x : Blk} {φ : Sm} {M : ℝ} (h : ∀ y ∈ Cq L x, |(φ : E3 → ℝ) y| ≤ M * ((L : ℝ) ^ x.lev) ^ (-P.dφ)) {y : E3} (hy : y ∈ cube x.pos) :
    |(fsp P L hL).evj x.lev y φ| ≤ M := by
  have h1 := lv_bd (P := P) hL.pos (x := x) (φ := φ) (α := 0) (M := M) (fun y hy => by simpa [wd] using h y hy) hy
  show |(lv P L x.lev φ : E3 → ℝ) y| ≤ M
  simpa [pa] using h1

/-- 势能对场的 Lipschitz 界。 -/
theorem V_lip (hL : Odd L) (hg : 0 < g₀) (h : Good g₀ A₀ g μ c) (x : Blk) {φ ψ : Sm} {M δ : ℝ} (hφ : ∀ y ∈ Cq L x, |(φ : E3 → ℝ) y| ≤ M * ((L : ℝ) ^ x.lev) ^ (-P.dφ))
    (hψ : ∀ y ∈ Cq L x, |(ψ : E3 → ℝ) y| ≤ δ * ((L : ℝ) ^ x.lev) ^ (-P.dφ)) (hδ : δ ≤ 1) :
    |(fsp P L hL).loc x (FSp.cV g μ c) (φ + ψ) - (fsp P L hL).loc x (FSp.cV g μ c) φ| ≤ 20 * A₀ * (1 + M) ^ 3 * δ := by
  have hc := evj_ct (P := P) hL x.lev (φ + ψ)
  have hc' := evj_ct (P := P) hL x.lev φ
  have i1 : IntegrableOn (fun y => g * (fsp P L hL).evj x.lev y (φ + ψ) ^ 4 + (μ - 6 * g * c) * (fsp P L hL).evj x.lev y (φ + ψ) ^ 2 + (3 * g * c ^ 2 - μ * c)) (cb x) volume :=
    ct_cb ((((hc.pow 4).const_mul _).add ((hc.pow 2).const_mul _)).add continuous_const) x
  have i2 : IntegrableOn (fun y => g * (fsp P L hL).evj x.lev y φ ^ 4 + (μ - 6 * g * c) * (fsp P L hL).evj x.lev y φ ^ 2 + (3 * g * c ^ 2 - μ * c)) (cb x) volume :=
    ct_cb ((((hc'.pow 4).const_mul _).add ((hc'.pow 2).const_mul _)).add continuous_const) x
  rw [loc_val, loc_val, ← integral_sub i1 i2]
  have h1 : ∀ y ∈ cb x, ‖(g * (fsp P L hL).evj x.lev y (φ + ψ) ^ 4 + (μ - 6 * g * c) * (fsp P L hL).evj x.lev y (φ + ψ) ^ 2 + (3 * g * c ^ 2 - μ * c)) -
      (g * (fsp P L hL).evj x.lev y φ ^ 4 + (μ - 6 * g * c) * (fsp P L hL).evj x.lev y φ ^ 2 + (3 * g * c ^ 2 - μ * c))‖ ≤ 20 * A₀ * (1 + M) ^ 3 * δ := fun y hy => by
    have hy' := cb_sub_cube hy
    have e1 : (fsp P L hL).evj x.lev y (φ + ψ) = (fsp P L hL).evj x.lev y φ + (fsp P L hL).evj x.lev y ψ := map_add _ _ _
    rw [e1, Real.norm_eq_abs, add_sub_add_right_eq_sub]
    exact quart_lip h.A_nonneg (hg.le.trans h.lo) h.hi h.c2 (evj_bd hL hφ hy') (evj_bd hL hψ hy') hδ
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cb x) (by rw [cb_vol]; exact ENNReal.one_lt_top) h1
  rw [Real.norm_eq_abs] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Measure.real, cb_vol, ENNReal.toReal_one, mul_one]

end

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {σ : (s.alg b).C → Yc} {g : Sm} (hg : Cs g)

/-- 响应的常数，对一切不超过 `N` 阶的导数。 -/
noncomputable def cSm (s : SD) : ℝ := ∑ n ∈ Finset.range (s.N + 1), ∑ l ∈ wds n, cSh s l

lemma cSh_le {l : List (Fin 3)} (hl : l.length ≤ s.N) : cSh s l ≤ cSm s :=
  (Finset.single_le_sum (f := fun l => cSh s l) (fun l _ => cSh_nonneg l) (mem_wds.2 le_rfl : l ∈ wds l.length)).trans
    (Finset.single_le_sum (f := fun n => ∑ l ∈ wds n, cSh s l) (fun n _ => Finset.sum_nonneg fun l _ => cSh_nonneg l) (Finset.mem_range.2 (by omega)))

lemma cSm_nonneg : 0 ≤ cSm s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun l _ => cSh_nonneg l

/-- 测试函数在终块附近的界。 -/
def GQ (s : SD) (F : Finset Blk) (g : Sm) (G : Blk → ℝ) : Prop := (∀ Q, 0 ≤ G Q) ∧ ∀ Q ∈ F, 1 ≤ Q.lev → ∀ x ∈ Cq s.L Q, ∀ l : List (Fin 3), l.length ≤ s.N → ∀ y : E3, ‖y - x‖ ≤ (s.L : ℝ) ^ Q.lev →
  |(pw l g : E3 → ℝ) y| ≤ G Q * (((s.L : ℝ) ^ Q.lev)⁻¹) ^ l.length

/-- 响应的大小，以块的边长为单位。 -/
noncomputable def aQ (s : SD) (G : Blk → ℝ) (Q : Blk) : ℝ := cSm s * G Q * ((s.L : ℝ) ^ Q.lev) ^ (3 - s.D.Δ)

lemma aQ_nonneg {G : Blk → ℝ} (h : ∀ Q, 0 ≤ G Q) (Q : Blk) : 0 ≤ aQ s G Q := by
  have := cSm_nonneg (s := s); have := s.L0; have := h Q; unfold aQ; positivity

/-- 响应，对算法的策略。 -/
noncomputable abbrev sF (b : Sm) (σ : (s.alg b).C → Yc) {g : Sm} (hg : Cs g) : Sm := sA (St b (K0 s)) σ hg

lemma sF_bd {G : Blk → ℝ} (hG : GQ s (fin' (St b (K0 s)) σ) g G) {Q : Blk} (hQ : Q ∈ fin' (St b (K0 s)) σ) (hk : 1 ≤ Q.lev) {x : E3} (hx : x ∈ Cq s.L Q) {l : List (Fin 3)} (hl : l.length ≤ s.N) :
    |(pw l (sF b σ hg) : E3 → ℝ) x| ≤ aQ s G Q * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length)) := by
  have hu : (0 : ℝ) < (s.L : ℝ) ^ Q.lev := by have := s.L0; positivity
  have h0 := hG.1 Q
  have h1 := sA_bd (S := St b (K0 s)) (σ := σ) rfl hg (mem_fin'.1 hQ).2 hk hx l (G := G Q) h0 (fun y hy => by simpa using hG.2 Q hQ hk x hx [] (Nat.zero_le _) y hy) fun y hy => hG.2 Q hQ hk x hx l hl y hy
  refine h1.trans ?_
  have e : ((s.L : ℝ) ^ Q.lev) ^ (3 - 2 * s.D.Δ - l.length) = ((s.L : ℝ) ^ Q.lev) ^ (3 - s.D.Δ) * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length)) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  rw [e, ← mul_assoc]
  unfold aQ
  have := cSh_le (s := s) hl
  gcongr

/-- 平移后的场仍然正则。 -/
lemma reg_sF (S : SM v) {G : Blk → ℝ} (hG : GQ s (fin' (St b (K0 s)) σ) g G) {t : ℝ} (ht : ∀ Q ∈ fin' (St b (K0 s)) σ, 1 ≤ Q.lev → |t| * aQ s G Q ≤ 1) :
    v.B.Reg v.C₁ (fin' (St b (K0 s)) σ) (Ph b (K0 s) σ + t • sF b σ hg) := by
  have hw : s1 s * (s.L : ℝ) ^ s.J ≤ max ((s.L : ℝ) ^ (s.J + 1)) (s1 s * (s.L : ℝ) ^ s.J) := le_max_right _ _
  set K' : SD.Cut s := K1 s 0 (by rw [norm_zero]; exact Nat.cast_nonneg _) (max ((s.L : ℝ) ^ (s.J + 1)) (s1 s * (s.L : ℝ) ^ s.J)) (le_max_left _ _) with hK
  have H : EH v K' := ⟨S.N1, S.Am0, hw, S.hC⟩
  have hϱ := s.ϱ1; have hL1 := s.L1
  have e1 : Ph b (K0 s) σ = (SD.cpt K' b).Phi (St b (K0 s)) σ := rfl
  have hu : ∀ Q : Blk, (0 : ℝ) < (s.L : ℝ) ^ Q.lev := fun Q => by have := s.L0; positivity
  have hsm : ∀ Q ∈ fin' (St b (K0 s)) σ, 1 ≤ Q.lev → ∀ l : List (Fin 3), l.length ≤ s.N → ∀ x ∈ Cq s.L Q, |(pw l (t • sF b σ hg) : E3 → ℝ) x| ≤ 1 * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length)) := fun Q hQ hk l hl x hx => by
    rw [map_smul]
    show |t * (pw l (sF b σ hg) : E3 → ℝ) x| ≤ _
    rw [abs_mul]
    have h2 := sF_bd hg hG hQ hk hx hl
    calc _ ≤ |t| * (aQ s G Q * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |t| * aQ s G Q * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (ht Q hQ hk) (Real.rpow_nonneg (hu Q).le _)
  have hCG : 1 ≤ CG s.L s.N := by
    unfold CG
    have h1 : (1 : ℝ) ≤ (s.L : ℝ) ^ 3 := one_le_pow₀ hL1.le
    have h2 : (1 : ℝ) ≤ (s.L : ℝ) ^ (s.N + 2) := one_le_pow₀ hL1.le
    nlinarith
  have hCR : 0 ≤ CR (n1 s.D.ρ) (SD.Ce s.N) s.L s.N := CG_le_CR (X := SD.cpt K' b) (N := s.N) s.D.n1ρ_ge (SD.Ce_spec s.N).1
  refine reg_of H (fun Q hQ hk x hx => ?_) fun Q hQ hk l hl hl1 x hx => ?_
  · have h1 := Phi_s1 b H (S := St b (K0 s)) (σ := σ) rfl (mem_fin'.1 hQ).2 hk hx
    have h2 := hsm Q hQ hk [] (Nat.zero_le _) x hx
    simp only [pw_nil, List.length_nil, Nat.cast_zero, add_zero] at h2
    have h3 : 1 ≤ c1 s := by
      unfold c1; nlinarith
    show |(Ph b (K0 s) σ : E3 → ℝ) x + ((t • sF b σ hg : Sm) : E3 → ℝ) x| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hu Q).le _)
  · have h1 : |(pw l (Ph b (K0 s) σ) : E3 → ℝ) x| ≤ CΦ s.L s.N * s.ϱ * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length)) :=
      (SD.ok K' b).Phi_big (S := St b (K0 s)) (σ := σ) rfl (mem_fin'.1 hQ).2 hk hl hl1 hx
    have h2 := hsm Q hQ hk l hl x hx
    rw [map_add]
    show |(pw l (Ph b (K0 s) σ) : E3 → ℝ) x + (pw l (t • sF b σ hg) : E3 → ℝ) x| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hu Q).le _)
    have h4 : CΦ s.L s.N + 1 ≤ CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N := by
      unfold CNw
      have h5 : (1 : ℝ) ≤ 2 ^ s.N := one_le_pow₀ (by norm_num)
      have h6 : 0 ≤ CG s.L s.N * 2 ^ s.N := by positivity
      linarith
    nlinarith

/-- 响应的范数。 -/
lemma pn_sF (hN : 2 ≤ s.N) {G : Blk → ℝ} (hG : GQ s (fin' (St b (K0 s)) σ) g G) {Q : Blk} (hQ : Q ∈ fin' (St b (K0 s)) σ) :
    (fld v.P s.L s.odd).p Q (sF b σ hg) ≤ if 1 ≤ Q.lev then aQ s G Q else 0 := by
  show pn v.P s.L Q (sF b σ hg) ≤ _
  have h30 := v.P.h16
  have hinv : v.P.h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv0 : 0 ≤ v.P.h⁻¹ := inv_nonneg.2 (by linarith)
  rw [pn_apply]
  have hle : C2 Q.pos (lv v.P s.L Q.lev (sF b σ hg)) ≤ if 1 ≤ Q.lev then aQ s G Q else 0 := by
    refine C2_le _ (by split_ifs; exacts [aQ_nonneg hG.1 Q, le_rfl]) fun α hα y hy => lv_bd (P := v.P) s.odd.pos (α := α) (fun y hy => ?_) hy
    rw [v.dφ]
    split_ifs with hk
    · exact sF_bd hg hG hQ hk hy (by rw [wd_len]; omega)
    · rw [zero_mul, sA_zero (S := St b (K0 s)) (σ := σ) rfl hg (mem_fin'.1 hQ).2 (by omega) hy, abs_zero]
  have h0 : 0 ≤ C2 Q.pos (lv v.P s.L Q.lev (sF b σ hg)) := apply_nonneg _ _
  calc _ ≤ 1 * C2 Q.pos (lv v.P s.L Q.lev (sF b σ hg)) := mul_le_mul_of_nonneg_right hinv h0
    _ ≤ _ := by rw [one_mul]; exact hle

/-- 前面的常数。 -/
noncomputable def cU (v : VB s) : ℝ := 20 * v.A₀ * (1 + s1 s) ^ 3 + 6 * v.β

/-- **两个外场处的条件配分函数之比。** -/
theorem ratio (S : SM v) (hN : 2 ≤ s.N) {G : Blk → ℝ} (hG : GQ s (fin' (St b (K0 s)) σ) g G) {t : ℝ} (ht : ∀ Q ∈ fin' (St b (K0 s)) σ, 1 ≤ Q.lev → |t| * aQ s G Q ≤ 1) :
    0 < v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J (Ph b (K0 s) σ + t • sF b σ hg) ∧ 0 < v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J (Ph b (K0 s) σ) ∧
    Real.log (v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J (Ph b (K0 s) σ + t • sF b σ hg)) - Real.log (v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J (Ph b (K0 s) σ)) ≤
      cU v * (|t| * ∑ Q ∈ (fin' (St b (K0 s)) σ).filter (fun Q => 1 ≤ Q.lev), aQ s G Q) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := v.p155 b (St b (K0 s)) σ
  set F := fin' (St b (K0 s)) σ with hF
  set Φ := Ph b (K0 s) σ
  set f := sF b σ hg with hf
  have hr : ∀ t' : ℝ, |t'| ≤ |t| → v.B.Reg v.C₁ F (Φ + t' • f) := fun t' h => reg_sF hg S hG fun Q hQ hk => (mul_le_mul_of_nonneg_right h (aQ_nonneg hG.1 Q)).trans (ht Q hQ hk)
  have hr0 : v.B.Reg v.C₁ F Φ := by have := hr 0 (by simp); rwa [zero_smul, add_zero] at this
  obtain ⟨z1, z2⟩ := p1 _ (hr t le_rfl)
  obtain ⟨z3, z4⟩ := p1 _ hr0
  refine ⟨z1, z3, ?_⟩
  have hA := A0_nonneg v; have hβ := v.se.β_nonneg
  set a := aQ s G with ha
  have ha0 : ∀ Q, 0 ≤ a Q := aQ_nonneg hG.1
  have hpf : ∀ Q ∈ F, (fld v.P s.L s.odd).p Q f ≤ if 1 ≤ Q.lev then a Q else 0 := fun Q hQ => pn_sF hg hN hG hQ
  -- 势能
  have hV : ∀ x ∈ F, |v.B.Vv v.V0 x (Φ + t • f) - v.B.Vv v.V0 x Φ| ≤ if 1 ≤ x.lev then 20 * v.A₀ * (1 + s1 s) ^ 3 * (|t| * a x) else 0 := fun x hx => by
    by_cases hk : 1 ≤ x.lev
    · have hne : x.lev ≠ 0 := by omega
      rw [if_pos hk]
      simp only [Bulk.Vv, if_neg hne]
      rw [v.Veq, v.Veq]
      have hw : s1 s * (s.L : ℝ) ^ s.J ≤ max ((s.L : ℝ) ^ (s.J + 1)) (s1 s * (s.L : ℝ) ^ s.J) := le_max_right _ _
      have H : EH v (K1 s 0 (by rw [norm_zero]; exact Nat.cast_nonneg _) (max ((s.L : ℝ) ^ (s.J + 1)) (s1 s * (s.L : ℝ) ^ s.J)) (le_max_left _ _)) := ⟨S.N1, S.Am0, hw, S.hC⟩
      refine V_lip (P := v.P) s.odd v.g0 (v.good x.lev) x (φ := Φ) (ψ := t • f) (fun y hy => ?_) (fun y hy => ?_) (ht x hx hk)
      · rw [v.dφ]; exact Phi_s1 b H (S := St b (K0 s)) (σ := σ) rfl (mem_fin'.1 hx).2 hk hy
      · rw [v.dφ]
        have h2 := sF_bd hg hG hx hk hy (l := []) (Nat.zero_le _)
        simp only [pw_nil, List.length_nil, Nat.cast_zero, add_zero] at h2
        show |t * (f : E3 → ℝ) y| ≤ _
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · rw [if_neg hk]
      have h0 : x.lev = 0 := by omega
      simp only [Bulk.Vv, if_pos h0]
      have h1 : v.V0 x (Φ + t • f) = v.V0 x Φ := (v.V0n x).loc _ _ fun y hy => by
        rw [Finset.mem_singleton.1 hy, add_sub_cancel_left, map_smul_eq_mul]
        have h2 := hpf x hx
        rw [if_neg hk] at h2
        rw [le_antisymm h2 (apply_nonneg _ _), mul_zero]
      rw [h1, sub_self, abs_zero]
  -- `j_Y`
  have hj : ∀ Y ∈ F.powerset, |v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + t • f) - v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y Φ| ≤
      if Conn (Tch s.L) Y then ∑ Q ∈ Y.filter (fun Q => 1 ≤ Q.lev), |t| * a Q * Bulk.bY v.β v.ρρ Y else 0 := fun Y hY => by
    have hYF := Finset.mem_powerset.1 hY
    have hrY : ∀ t' : ℝ, |t'| ≤ |t| → v.B.Reg v.C₁ Y (Φ + t' • f) := fun t' h Q hQ => hr t' h Q (hYF hQ)
    have hrY0 : v.B.Reg v.C₁ Y Φ := fun Q hQ => hr0 Q (hYF hQ)
    have hbY : 0 ≤ Bulk.bY v.β v.ρρ Y := (Jet.J_nonneg _ _).trans (p4 Y hYF Φ hrY0 0 fun x _ => by rw [map_zero]; exact zero_le_one).2
    have hR : 0 ≤ if Conn (Tch s.L) Y then ∑ Q ∈ Y.filter (fun Q => 1 ≤ Q.lev), |t| * a Q * Bulk.bY v.β v.ρρ Y else 0 := by
      split_ifs
      · exact Finset.sum_nonneg fun Q _ => mul_nonneg (mul_nonneg (abs_nonneg _) (ha0 Q)) hbY
      · exact le_rfl
    by_cases hc : Conn (Tch s.L) Y ∧ ∀ x ∈ Y, 1 ≤ x.lev
    · rw [if_pos hc.1, Finset.filter_true_of_mem hc.2, ← Finset.sum_mul, ← Finset.mul_sum]
      set m := ∑ Q ∈ Y, a Q with hm
      have hm0 : 0 ≤ m := Finset.sum_nonneg fun Q _ => ha0 Q
      have hpm : ∀ x ∈ Y, (fld v.P s.L s.odd).p x f ≤ m := fun x hx => by
        have h1 := hpf x (hYF hx)
        rw [if_pos (hc.2 x hx)] at h1
        exact h1.trans (Finset.single_le_sum (f := a) (fun Q _ => ha0 Q) hx)
      rcases hm0.eq_or_lt with h0 | h0
      · have h1 : v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + t • f) = v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y Φ := p2 Y _ _ fun x hx => by
          rw [add_sub_cancel_left, map_smul_eq_mul, le_antisymm ((hpm x hx).trans h0.symm.le) (apply_nonneg _ _), mul_zero]
        rw [h1, sub_self, abs_zero, ← h0, mul_zero, zero_mul]
      · set ψ : ℝ → ℂ := fun u => ((v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + u • f) : ℝ) : ℂ) with hψ
        have hd : ∀ u ∈ Icc (-|t|) |t|, ∃ d : ℂ, HasDerivAt ψ d u ∧ ‖d‖ ≤ m * Bulk.bY v.β v.ρρ Y := fun u hu => by
          have h1 := p4 Y hYF (Φ + u • f) (hrY u (abs_le.2 hu)) (m⁻¹ • f) fun x hx => by
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_one]; exact hpm x hx
          set h : ℝ → ℂ := fun w => ((v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + u • f + w • m⁻¹ • f) : ℝ) : ℂ) with hh
          have h2 : HasDerivAt h (deriv h 0) 0 := h1.1.diff.hasDerivAt
          have h3 : ‖deriv h 0‖ ≤ Bulk.bY v.β v.ρρ Y := by
            refine le_trans ?_ h1.2
            unfold Jet.J; have := norm_nonneg (h 0); have := norm_nonneg (deriv (deriv h) 0); linarith
          have e : ψ = fun u' => h (m * (u' - u)) := by
            funext u'; simp only [hψ, hh]
            have e9 : Φ + u' • f = Φ + u • f + (m * (u' - u)) • m⁻¹ • f := by
              have h11 : m * (u' - u) * m⁻¹ = u' - u := by field_simp
              rw [smul_smul, h11, add_assoc, ← add_smul]; congr 2; ring
            rw [e9]
          refine ⟨m * deriv h 0, ?_, ?_⟩
          · rw [e]
            have h4 : HasDerivAt (fun u' : ℝ => m * (u' - u)) m u := by simpa using ((hasDerivAt_id u).sub_const u).const_mul m
            have h5 : HasDerivAt h (deriv h 0) (m * (u - u)) := by rw [sub_self, mul_zero]; exact h2
            have h6 := HasDerivAt.scomp u h5 h4
            rw [Complex.real_smul] at h6; exact h6
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
            exact mul_le_mul_of_nonneg_left h3 h0.le
        choose! d hd1 hd2 using hd
        have h7 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := ψ) (f' := d) (s := Icc (-|t|) |t|) (x := 0) (y := t) (C := m * Bulk.bY v.β v.ρρ Y)
          (fun u hu => (hd1 u hu).hasDerivWithinAt) hd2 (convex_Icc _ _) ⟨by have := abs_nonneg t; linarith, abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
        have h8 : ψ t - ψ 0 = ((v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + t • f) - v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y Φ : ℝ) : ℂ) := by
          simp only [hψ, zero_smul, add_zero]; push_cast; ring
        rw [h8, Complex.norm_real, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h7
        exact h7.trans (le_of_eq (by ring))
    · have hs : v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + t • f) = 0 := p3 Y hYF _ (hrY t le_rfl) hc
      have hs' : v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y Φ = 0 := p3 Y hYF _ hrY0 hc
      rw [hs, hs', sub_self, abs_zero]; exact hR
  have e1 : Real.log (v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J (Φ + t • f)) - Real.log (v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J Φ) =
      ∑ x ∈ F, (v.B.Vv v.V0 x Φ - v.B.Vv v.V0 x (Φ + t • f)) + ∑ Y ∈ F.powerset, (v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y Φ - v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + t • f)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith
  rw [e1]
  have b1 : ∑ x ∈ F, (v.B.Vv v.V0 x Φ - v.B.Vv v.V0 x (Φ + t • f)) ≤ 20 * v.A₀ * (1 + s1 s) ^ 3 * (|t| * ∑ Q ∈ F.filter (fun Q => 1 ≤ Q.lev), a Q) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun x hx => ?_
    have := (abs_le.1 (hV x hx)).1
    linarith
  have b2 : ∑ Y ∈ F.powerset, (v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y Φ - v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + t • f)) ≤ 6 * v.β * (|t| * ∑ Q ∈ F.filter (fun Q => 1 ≤ Q.lev), a Q) := by
    have c1 : ∑ Y ∈ F.powerset, (v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y Φ - v.B.jY (Ωf (St b (K0 s)) σ) v.V0 s.J Y (Φ + t • f)) ≤
        ∑ Y ∈ F.powerset.filter (Conn (Tch s.L)), ∑ Q ∈ Y.filter (fun Q => 1 ≤ Q.lev), |t| * a Q * Bulk.bY v.β v.ρρ Y := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun Y hY => ?_
      have := (abs_le.1 (hj Y hY)).1
      linarith
    refine c1.trans ?_
    have c2 : ∑ Y ∈ F.powerset.filter (Conn (Tch s.L)), ∑ Q ∈ Y.filter (fun Q => 1 ≤ Q.lev), |t| * a Q * Bulk.bY v.β v.ρρ Y =
        ∑ Q ∈ F.filter (fun Q => 1 ≤ Q.lev), ∑ Y ∈ (F.powerset.filter (Conn (Tch s.L))).filter (fun Y => Q ∈ Y), |t| * a Q * Bulk.bY v.β v.ρρ Y := by
      refine Finset.sum_comm' fun Y Q => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h1 h3, h4⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, _, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
    rw [c2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun Q _ => ?_
    rw [← Finset.mul_sum]
    calc _ ≤ |t| * a Q * (6 * v.β) := mul_le_mul_of_nonneg_left (p5 Q) (mul_nonneg (abs_nonneg _) (ha0 Q))
      _ = _ := by ring
  unfold cU; linarith

end

end FC

end Flow

end ConformalPhi4
