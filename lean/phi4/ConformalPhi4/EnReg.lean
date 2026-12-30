/-
命题 15.10：竞争者的场在远处不变，原来的场与竞争者的场都满足命题 15.5 的条件。
-/
import ConformalPhi4.EnF

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt

namespace Cpt

open Classical in
section

variable {A : Alg} {T : A.Sta} (X : Cpt A T) {S : Strat A.C} {σ : A.C → Yc}

/-- 过渡区之外余项为零。 -/
lemma Er_out {x : E3} (hx : X.r₂ + 3 * (A.L : ℝ) ^ (A.J + 1) < ‖x - X.z‖) : (X.Er S σ : E3 → ℝ) x = 0 := by
  have hL := Lpos (A := A)
  have hJ : (0 : ℝ) < (A.L : ℝ) ^ (A.J + 1) := by positivity
  have h0 : ∀ c : A.C, (A.L : ℝ) ^ (c.1.lev + 1) ≤ (A.L : ℝ) ^ (A.J + 1) := fun c => pow_up (by have := A.Cl_lev _ c.2; omega)
  have h0' : ∀ c : A.C, (A.L : ℝ) ^ c.1.lev ≤ (A.L : ℝ) ^ (A.J + 1) := fun c => pow_up (by have := A.Cl_lev _ c.2; omega)
  have hbx : (X.b : E3 → ℝ) x = 0 := by
    have h1 := X.ab x
    rw [X.a_out x (by linarith)] at h1
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  unfold Er
  show ((∑ c ∈ Ef S σ, X.Gc c.1 (σ c).2 : Sm) : E3 → ℝ) x + ((∑ c ∈ Ef S σ, X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1) : Sm) : E3 → ℝ) x +
    ((∑ Q ∈ T.Cs, X.D.it A.L (A.J + 1) (mQ T Q) (X.FQ Q) : Sm) : E3 → ℝ) x = 0
  rw [sm_sum_apply, sm_sum_apply, sm_sum_apply]
  have k1 : ∑ c ∈ Ef S σ, (X.Gc c.1 (σ c).2 : E3 → ℝ) x = 0 := Finset.sum_eq_zero fun c _ => by
    by_contra h
    have h1 : x ∈ Bc A.L c.1 := by
      by_contra h2
      refine h ?_
      show _ * (X.D.Ic A.L c.1 (σ c).2 : E3 → ℝ) x = 0
      rw [X.D.Ic_supp A.odd.pos c.1 _ h2, mul_zero]
    have h2 : (X.b : E3 → ℝ) (ct A.L c.1) ≠ 0 := fun h2 => h (by
      show ((X.b : E3 → ℝ) (ct A.L c.1) * 1 - (X.b : E3 → ℝ) x) * _ = 0
      rw [h2, hbx]; ring)
    have h3 : ‖ct A.L c.1 - X.z‖ ≤ X.r₂ := by
      by_contra h4; push Not at h4
      refine h2 ?_
      have h5 := X.ab (ct A.L c.1)
      rw [X.a_out _ h4] at h5
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
    have h4 := Bc_ct h1
    have h5 := norm_sub_le_norm_sub_add_norm_sub x (ct A.L c.1) X.z
    have := h0 c
    linarith
  have k2 : ∑ c ∈ Ef S σ, (X.D.it A.L c.1.lev (mc c (σ c)) (X.Fc c.1 (σ c).1) : E3 → ℝ) x = 0 := Finset.sum_eq_zero fun c _ => by
    by_contra h
    rcases Nat.eq_zero_or_pos c.1.lev with h1 | h1
    · have h2 : mc c (σ c) = 0 := by unfold mc; omega
      rw [h2] at h
      have h3 := (X.Fc_near h).2
      have := h0 c
      linarith
    · obtain ⟨w, h2, h3⟩ := X.it_near (q := mc c (σ c)) (by unfold mc; omega) h
      have h4 := (X.Fc_near h2).2
      have h5 := norm_sub_le_norm_sub_add_norm_sub x w X.z
      rw [norm_sub_rev x w] at h5
      have := h0 c; have := h0' c
      linarith
  have k3 : ∑ Q ∈ T.Cs, (X.D.it A.L (A.J + 1) (mQ T Q) (X.FQ Q) : E3 → ℝ) x = 0 := Finset.sum_eq_zero fun Q _ => by
    by_contra h
    obtain ⟨w, h2, h3⟩ := X.it_near (q := mQ T Q) (by unfold mQ; omega) h
    have h4 := (X.FQ_near h2).2
    have h5 := norm_sub_le_norm_sub_add_norm_sub x w X.z
    rw [norm_sub_rev x w] at h5
    linarith
  rw [k1, k2, k3, add_zero, add_zero]

lemma Phi'_out {x : E3} (hx : X.r₂ + 3 * (A.L : ℝ) ^ (A.J + 1) < ‖x - X.z‖) : (X.Phi' S σ : E3 → ℝ) x = (X.Phi S σ : E3 → ℝ) x := by
  have hL := Lpos (A := A)
  have hJ : (0 : ℝ) < (A.L : ℝ) ^ (A.J + 1) := by positivity
  have h1 := X.ab x
  have h2 := X.a_out x (by linarith)
  rw [h2] at h1
  have h3 : (X.b : E3 → ℝ) x = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  show (X.a : E3 → ℝ) x * (X.Phi S σ : E3 → ℝ) x + (X.b : E3 → ℝ) x * (X.PhiG S σ : E3 → ℝ) x + (X.Er S σ : E3 → ℝ) x = _
  rw [X.Er_out hx, h2, h3]; ring

end

end Cpt

open Classical in
section

/-- 两个场在块的邻域中相同，则在块上的半范数的差为零。 -/
lemma pn_zero {P : CPar} {L : ℕ} (hL : 0 < L) {x : Blk} {φ ψ : Sm} {U : Set E3} (hU : IsOpen U) (h : ∀ y ∈ U, (φ : E3 → ℝ) y = (ψ : E3 → ℝ) y)
    (hx : Cq L x ⊆ U) : pn P L x (φ - ψ) = 0 := by
  have h1 : C2 x.pos (lv P L x.lev (φ - ψ)) ≤ 0 := C2_le _ le_rfl fun α _ y hy => by
    refine lv_bd (P := P) hL (α := α) (M := 0) (fun y hy => ?_) hy
    rw [zero_mul, pw_loc hU (f := φ - ψ) (fun w hw => by show (φ : E3 → ℝ) w - (ψ : E3 → ℝ) w = 0; rw [h w hw, sub_self]) _ y (hx hy), abs_zero]
  rw [pn_apply, le_antisymm h1 (apply_nonneg _ _), mul_zero]

variable {s : SD} (v : VB s) (b : Sm) (K : SD.Cut s)

/-- 原来的场的大小（以 `u^{-Δ}` 计）。 -/
noncomputable def s1 (s : SD) : ℝ := s.Am + CA s.L s.N * s.ϱ

/-- 竞争者多出的部分。 -/
noncomputable def c1 (s : SD) : ℝ := (CG s.L s.N + CR (n1 s.D.ρ) (SD.Ce s.N) s.L s.N) * s.ϱ

/-- 能量不等式的参数条件。 -/
structure EH : Prop where
  N1 : 1 ≤ s.N
  Am0 : 0 ≤ s.Am
  hw : s1 s * (s.L : ℝ) ^ s.J ≤ K.w
  hC : CReg v.P v.A₀ (s1 s + c1 s) (CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N * s.ϱ) ≤ v.C₁

variable {v K}

lemma CReg_mono {P : CPar} {A₀ a a' q q' : ℝ} (hA : 0 ≤ A₀) (h0 : 0 ≤ a) (h : a ≤ a') (hq : 0 ≤ q) (h' : q ≤ q') : CReg P A₀ a q ≤ CReg P A₀ a' q' := by
  unfold CReg
  have h1 : a ^ 4 ≤ a' ^ 4 := pow_le_pow_left₀ h0 h 4
  have h2 : q ^ 2 ≤ q' ^ 2 := pow_le_pow_left₀ hq h' 2
  refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) P.κ0))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two) (by positivity) (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 * A₀)
  linarith

variable (H : EH v K) {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) {σ : (s.alg b).C → Yc}

include b in
lemma s1_nonneg : 0 ≤ s.Am → 0 ≤ s1 s := fun h => by
  have h1 : 0 < CA s.L s.N := by
    have := CΦ_pos (A := s.alg b) (N := s.N)
    have h2 : 0 ≤ (s.L : ℝ) ^ 5 := by positivity
    show 0 < (s.L : ℝ) ^ 5 + 3 * CΦ s.L s.N
    have h3 : 0 < CΦ s.L s.N := this
    linarith
  have := s.ϱ1
  unfold s1; positivity

include b K in
lemma c1_nonneg : 0 ≤ c1 s := by
  have h1 := CG_pos (A := s.alg b) (N := s.N)
  have h2 : 0 ≤ CR (n1 s.D.ρ) (SD.Ce s.N) s.L s.N := CG_le_CR (X := SD.cpt K b) (N := s.N) s.D.n1ρ_ge (SD.Ce_spec s.N).1
  have h3 : 0 < CG s.L s.N := h1
  have := s.ϱ1
  unfold c1; positivity

include b K in
lemma CNw_ge : CΦ s.L s.N ≤ CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N := by
  have h1 : 0 < CG s.L s.N := CG_pos (A := s.alg b) (N := s.N)
  have h2 : 0 ≤ CR (n1 s.D.ρ) (SD.Ce s.N) s.L s.N := CG_le_CR (X := SD.cpt K b) (N := s.N) s.D.n1ρ_ge (SD.Ce_spec s.N).1
  unfold CNw
  have h3 : (0 : ℝ) ≤ 2 ^ s.N := by positivity
  have h4 := mul_nonneg h1.le h3
  linarith

/-- 终块在 `Cl` 中。 -/
lemma fin_Cl {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) (hk : 1 ≤ Q.lev) : Q ∈ s.Cl := by
  have h1 := Om_le s.odd.pos hk hQ.1
  refine s.mem_Cl.2 ⟨h1, fun k => ?_⟩
  have h2 := VB.Om_Q b (S := S) (σ := σ) hk hQ.1 k
  have h3 : |ctr s.L ⟨Q.lev, Q.pos⟩ k| = (s.L : ℤ) ^ Q.lev * |Q.pos k| := by
    show |(s.L : ℤ) ^ Q.lev * Q.pos k| = _
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have h4 : (1 : ℤ) ≤ (s.L : ℤ) ^ Q.lev := one_le_pow₀ (by exact_mod_cast s.odd.pos)
  have h5 : |Q.pos k| ≤ (s.L : ℤ) ^ Q.lev * |Q.pos k| := le_mul_of_one_le_left (abs_nonneg _) h4
  have h6 := side_pos s.odd.pos (⟨Q.lev, Q.pos⟩ : Blk)
  have h7 := s.hM; have h8 := s.hMc
  have := abs_nonneg (Q.pos k)
  omega

include H hS

/-- 原来的场的大小。 -/
lemma Phi_s1 {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) (hk : 1 ≤ Q.lev) {x : E3} (hx : x ∈ Cq s.L Q) :
    |((SD.cpt K b).Phi S σ : E3 → ℝ) x| ≤ s1 s * ((s.L : ℝ) ^ Q.lev) ^ (-s.D.Δ) := by
  have h1 := (SD.ok K b).Phi_sup hS hQ hk H.N1 hx
  have h2 := fin_amp hS hQ hk (Finset.mem_filter.2 ⟨fin_Cl b hQ hk, hk⟩)
  have h3 : |amp (SD.cpt K b) Q σ| ≤ s.Am * ((s.L : ℝ) ^ Q.lev) ^ (-s.D.Δ) := by
    have h4 : |s.ampV b Q σ| ≤ s.Am * ((s.L : ℝ) ^ Q.lev) ^ (-s.D.Δ) := not_lt.1 h2
    refine le_trans (le_of_eq ?_) h4
    congr 1
  refine h1.trans ?_
  rw [s1, add_mul]
  exact add_le_add h3 le_rfl

lemma Phi_d {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) (hk : 1 ≤ Q.lev) {l : List (Fin 3)} (hl : l.length ≤ s.N) (hl1 : 1 ≤ l.length) {x : E3} (hx : x ∈ Cq s.L Q) :
    |(pw l ((SD.cpt K b).Phi S σ) : E3 → ℝ) x| ≤ CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N * s.ϱ * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length)) := by
  refine ((SD.ok K b).Phi_big hS hQ hk hl hl1 hx).trans ?_
  have hL := s.L0
  have := s.ϱ1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (CNw_ge b (K := K)) (by linarith)) (Real.rpow_nonneg (by positivity) _)

lemma Phi'_d {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) (hk : 1 ≤ Q.lev) {l : List (Fin 3)} (hl : l.length ≤ s.N) (hl1 : 1 ≤ l.length) {x : E3} (hx : x ∈ Cq s.L Q) :
    |(pw l ((SD.cpt K b).Phi' S σ) : E3 → ℝ) x| ≤ CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N * s.ϱ * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length)) := by
  refine (SD.ok K b).new_big hS hQ hk H.N1 (A₀ := s1 s) ?_ (fun y hy => Phi_s1 b H hS hQ hk hy) H.hw hl hl1 hx
  have h1 : 0 < CΦ s.L s.N := CΦ_pos (A := s.alg b) (N := s.N)
  have h2 : 0 ≤ (s.L : ℝ) ^ 5 := by have := s.L0; positivity
  have h3 := s.ϱ1
  have h4 := H.Am0
  show CΦ s.L s.N * s.ϱ ≤ s.Am + ((s.L : ℝ) ^ 5 + 3 * CΦ s.L s.N) * s.ϱ
  nlinarith [mul_nonneg h1.le (by linarith : 0 ≤ s.ϱ), mul_nonneg h2 (by linarith : 0 ≤ s.ϱ)]

lemma Phi'_s {Q : Blk} (hQ : Fin' (Ωf S σ) s.L Q) (hk : 1 ≤ Q.lev) {x : E3} (hx : x ∈ Cq s.L Q) :
    |((SD.cpt K b).Phi' S σ : E3 → ℝ) x| ≤ |(K.a : E3 → ℝ) x| * |((SD.cpt K b).Phi S σ : E3 → ℝ) x| + c1 s * ((s.L : ℝ) ^ Q.lev) ^ (-s.D.Δ) :=
  (SD.ok K b).new_sup hS hQ hk hx

omit hS in
/-- 有界的场满足 `Reg`。 -/
lemma reg_of {Y : Finset Blk} {φ : Sm} (h1 : ∀ Q ∈ Y, 1 ≤ Q.lev → ∀ x ∈ Cq s.L Q, |(φ : E3 → ℝ) x| ≤ (s1 s + c1 s) * ((s.L : ℝ) ^ Q.lev) ^ (-s.D.Δ))
    (h2 : ∀ Q ∈ Y, 1 ≤ Q.lev → ∀ l : List (Fin 3), l.length ≤ s.N → 1 ≤ l.length → ∀ x ∈ Cq s.L Q,
      |(pw l φ : E3 → ℝ) x| ≤ CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N * s.ϱ * ((s.L : ℝ) ^ Q.lev) ^ (-(s.D.Δ + l.length))) : v.B.Reg v.C₁ Y φ := fun Q hQ hk f hf => by
  have h3 := G_exp (P := v.P) s.odd v.g0 (v.good Q.lev) Q (φ := φ) (s := s1 s + c1 s) (q := CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N * s.ϱ)
    (by rw [v.dφ]; exact h1 Q hQ hk) (by rw [v.dφ]; exact fun l hl hl1 => h2 Q hQ hk l (hl.trans v.σN) hl1) hf
  refine le_trans (le_of_eq ?_) (h3.trans H.hC)
  simp only [v.Veq]

lemma reg_Phi : v.B.Reg v.C₁ (fin' S σ) ((SD.cpt K b).Phi S σ) := by
  refine reg_of H (fun Q hQ hk x hx => (Phi_s1 b H hS (mem_fin'.1 hQ).2 hk hx).trans ?_) fun Q hQ hk l hl hl1 x hx => Phi_d b H hS (mem_fin'.1 hQ).2 hk hl hl1 hx
  have := c1_nonneg b (K := K)
  have hL := s.L0
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)

lemma reg_Phi' : v.B.Reg v.C₁ (fin' S σ) ((SD.cpt K b).Phi' S σ) := by
  refine reg_of H (fun Q hQ hk x hx => (Phi'_s b H hS (mem_fin'.1 hQ).2 hk hx).trans ?_) fun Q hQ hk l hl hl1 x hx => Phi'_d b H hS (mem_fin'.1 hQ).2 hk hl hl1 hx
  have h1 := Phi_s1 b H hS (mem_fin'.1 hQ).2 hk hx
  have h2 : |(K.a : E3 → ℝ) x| ≤ 1 := (SD.ok K b).a_le x
  have h3 := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
  rw [add_mul]; linarith

end

end FC

end Flow

end ConformalPhi4
