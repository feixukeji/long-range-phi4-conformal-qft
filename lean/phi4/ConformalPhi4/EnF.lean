/-
命题 15.10：把 §15.4 的可变尺度配分函数用到揭示算法的最终状态。

`VB s`：体的临界流（命题 15.5 的前提）与势能。
`W₀ b`：固定最粗的场 `b` 时的权。
`Fr_val`：`F_𝔈(τ) = -ln κ - ln Zi(Ω; Φ)`，`Φ` 是 `𝔈` 中的噪声 `τ` 与 `b` 产生的场。
-/
import ConformalPhi4.PotBd
import ConformalPhi4.CompetStrat

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cluster ActBound Cpt

open Classical in
section

/-- 第 0 层的块的范围。 -/
noncomputable def SD.Bx (s : SD) : Finset Pos := Fintype.piFinset fun _ => Finset.Icc (-(s.M : ℤ)) s.M

/-- 体的临界流与势能。 -/
structure VB (s : SD) where
  P : CPar
  dφ : P.dφ = s.D.Δ
  B : Bulk (fld P s.L s.odd)
  hN : B.N = Nz s.D P s.odd s.large
  fl : B.IsFlow
  κ₀ : ℝ
  cP : ℝ
  R : ℝ
  M₁ : ℝ
  Mm : ℝ
  aa : ℝ
  β : ℝ
  C₁ : ℝ
  ρρ : ℝ
  est : B.Est κ₀ cP R
  R2 : 2 < R
  sm : SmallI2 s.L κ₀ (2 ^ Dg s.L) cP (Bulk.ρR R) M₁ Mm aa β
  se : Bulk.SmallEnd s.L C₁ M₁ β ρρ
  g₀ : ℝ
  A₀ : ℝ
  g0 : 0 < g₀
  gk : ℕ → ℝ
  μk : ℕ → ℝ
  ck : ℕ → ℝ
  good : ∀ k, Good g₀ A₀ (gk k) (μk k) (ck k)
  Veq : ∀ x φ, B.V x φ = (fsp P s.L s.odd).loc x (FSp.cV (gk x.lev) (μk x.lev) (ck x.lev)) φ
  V0 : Blk → Sm → ℝ
  V0n : ∀ x, (fld P s.L s.odd).Nice {x} (V0 x)
  V00 : ∀ x : Blk, x.lev = 0 → (∀ k, 2 * |x.pos k| ≤ s.ρ₀) → V0 x = B.V x
  /-- 单位块上势能的下界 -/
  cV : ℝ
  cV0 : 0 ≤ cV
  V0lo : ∀ x φ, -cV ≤ V0 x φ
  σN : P.σ ≤ s.N

variable {s : SD} (v : VB s) (b : Sm)

namespace VB

/-- 归一化，使权 `≤ 1`。 -/
noncomputable def κc : ℝ := Real.exp (-(v.cV * (s.Bx.image (Blk.mk 0)).card))

lemma κ0 : 0 < v.κc := Real.exp_pos _

lemma κ1 (φ : Sm) : v.κc * ∏ x ∈ s.Bx.image (Blk.mk 0), Real.exp (-v.V0 x φ) ≤ 1 := by
  rw [κc, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_one_iff]
  have : ∑ x ∈ s.Bx.image (Blk.mk 0), -v.V0 x φ ≤ (s.Bx.image (Blk.mk 0)).card • v.cV := Finset.sum_le_card_nsmul _ _ _ fun x _ => by linarith [v.V0lo x φ]
  rw [nsmul_eq_mul] at this; linarith

/-- 未归一化的权。 -/
noncomputable def Gu (φ : Sm) : ℝ := ∏ x ∈ s.Bx.image (Blk.mk 0), Real.exp (-v.V0 x φ)

lemma Gu_pos (φ : Sm) : 0 < v.Gu φ := Finset.prod_pos fun _ _ => Real.exp_pos _

lemma Gu_meas : Measurable v.Gu := Finset.measurable_prod _ fun x _ => ((v.V0n x).meas.neg).exp

lemma Gu_bd (φ : Sm) : |v.Gu φ| ≤ v.κc⁻¹ := by
  rw [abs_of_pos (v.Gu_pos φ), ← one_div, le_div_iff₀ v.κ0, mul_comm]; exact v.κ1 φ

/-- 权。 -/
noncomputable def W0 (σ : (s.alg b).C → Yc) : ℝ≥0∞ := ENNReal.ofReal (v.κc * v.Gu (b + ∑ c, s.D.Ic s.L c.1 (σ c).1))

lemma sum_meas : Measurable fun σ : (s.alg b).C → Yc => b + ∑ c, s.D.Ic s.L c.1 (σ c).1 :=
  (Finset.measurable_sum _ fun c _ => (s.D.Ic_meas _).comp (measurable_fst.comp (measurable_pi_apply c))).const_add _

lemma W0_wt : Wt (v.W0 b) where
  meas := ((v.Gu_meas.comp (sum_meas b)).const_mul _).ennreal_ofReal
  pos σ := ENNReal.ofReal_pos.2 (mul_pos v.κ0 (v.Gu_pos _))
  le_one σ := ENNReal.ofReal_le_one.2 (v.κ1 _)
  fst σ τ h := by simp only [W0, h]

/-- 不碰 `𝖰` 之外的块。 -/
lemma Om_Q {S : Strat (s.alg b).C} {σ : (s.alg b).C → Yc} {j : ℕ} (hj : 1 ≤ j) {a : Pos} (ha : a ∈ Ωf S σ j) (k : Fin 3) :
    2 * |ctr s.L ⟨j, a⟩ k| + side s.L ⟨j, a⟩ ≤ s.ρ₀ := by
  by_contra h
  exact not_bad s.odd.pos hj ha (Or.inl (Or.inr (Or.inr ⟨hj, k, not_le.1 h⟩)))

/-- `𝖰` 中的块的子块。 -/
lemma child_Q {S : Strat (s.alg b).C} {σ : (s.alg b).C → Yc} {i : ℕ} {a : Pos} (ha : par s.L a ∈ Ωf S σ (i + 1)) (k : Fin 3) :
    2 * |a k| ≤ s.ρ₀ := by
  have h1 := Om_Q b (S := S) (σ := σ) (by omega) ha k
  have h2 := sub_up s.odd (⟨i, a⟩ : Blk) k
  have h3 := side_pos s.odd.pos (⟨i, a⟩ : Blk)
  simp only [up] at h2
  have h4 := abs_sub_abs_le_abs_sub (ctr s.L ⟨i, a⟩ k) (ctr s.L ⟨i + 1, par s.L a⟩ k)
  have h5 : 2 * |ctr s.L ⟨i, a⟩ k| ≤ s.ρ₀ := by linarith
  have h6 : |ctr s.L ⟨i, a⟩ k| = (s.L : ℤ) ^ i * |a k| := by
    show |(s.L : ℤ) ^ i * a k| = _
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have h7 : (1 : ℤ) ≤ (s.L : ℤ) ^ i := one_le_pow₀ (by exact_mod_cast s.odd.pos)
  have h8 : |a k| ≤ (s.L : ℤ) ^ i * |a k| := le_mul_of_one_le_left (abs_nonneg _) h7
  linarith

/-- 条件配分函数。 -/
theorem Zm_val {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) (σ τ : (s.alg b).C → Yc) :
    Zm (v.W0 b) (Ef S σ) τ = ENNReal.ofReal (v.κc * v.B.Zi (Ωf S σ) v.V0 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (τ c).1)) := by
  obtain ⟨S', h1, h2, _⟩ := Zi_Zg v.B v.hN (Ωf S σ) v.V0 (fun _ => 0)
  have hm : Measurable fun φ => v.κc * v.Gu φ := v.Gu_meas.const_mul _
  have h3 := lm_Zg (D := s.D) (s.alg b) rfl (lev_Ω (Ef S σ) σ) (E := Ef S σ) (fun c => ⟨fun h => fin_ex hS h, fun h => stop_all hS h⟩)
    (fun j hj => by
      by_contra h
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h
      have := Om_le s.odd.pos (by omega) ha
      omega)
    (fun i a hi h => by
      have h4 : par s.L a ∈ Ωf S σ (i + 1) := by
        by_contra h5
        exact h ⟨a, fun k => by rw [sub_self, abs_zero]; positivity, h5⟩
      refine s.mem_Cl.2 ⟨hi.le, fun k => ?_⟩
      have h5 := child_Q b h4 k
      have h6 := s.hM; have h7 := s.hMc
      have := abs_nonneg (a k)
      show |a k| ≤ _
      omega) (S := S') h1 (G := fun φ => v.κc * v.Gu φ) hm
    (fun φ => (mul_pos v.κ0 (v.Gu_pos φ)).le) (M := 1) (fun φ => by
      rw [abs_of_pos (mul_pos v.κ0 (v.Gu_pos φ))]; exact v.κ1 φ) b τ
  refine h3.trans (congrArg _ ?_)
  have h4 := Zg_add s.D (L := s.L) (S := S') v.Gu_meas v.Gu_bd v.Gu_meas v.Gu_bd v.κc 0 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (τ c).1)
  simp only [zero_mul, add_zero] at h4
  rw [h2 s.J]
  exact h4

lemma Fr_val {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) (σ τ : (s.alg b).C → Yc)
    (hp : 0 < v.B.Zi (Ωf S σ) v.V0 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (τ c).1)) :
    Fr (v.W0 b) (Ef S σ) τ = -Real.log v.κc + -Real.log (v.B.Zi (Ωf S σ) v.V0 s.J (b + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (τ c).1)) := by
  rw [Fr, v.Zm_val b hS, ENNReal.toReal_ofReal (mul_pos v.κ0 hp).le, Real.log_mul v.κ0.ne' hp.ne']; ring

/-- 命题 15.5 用到最终的水平族。 -/
theorem p155 (S : Strat (s.alg b).C) (σ : (s.alg b).C → Yc) :
    (∀ Φ, v.B.Reg v.C₁ (fin' S σ) Φ → 0 < v.B.Zi (Ωf S σ) v.V0 s.J Φ ∧
      -Real.log (v.B.Zi (Ωf S σ) v.V0 s.J Φ) = v.B.EΩ (Ωf S σ) s.J + ∑ x ∈ fin' S σ, v.B.Vv v.V0 x Φ +
        ∑ Y ∈ (fin' S σ).powerset, v.B.jY (Ωf S σ) v.V0 s.J Y Φ) ∧
    (∀ Y Φ Ψ, (∀ x ∈ Y, (fld v.P s.L s.odd).p x (Φ - Ψ) = 0) → v.B.jY (Ωf S σ) v.V0 s.J Y Φ = v.B.jY (Ωf S σ) v.V0 s.J Y Ψ) ∧
    (∀ Y ⊆ fin' S σ, ∀ Φ, v.B.Reg v.C₁ Y Φ → ¬ (Conn (Tch s.L) Y ∧ ∀ x ∈ Y, 1 ≤ x.lev) →
      v.B.jY (Ωf S σ) v.V0 s.J Y Φ = 0) ∧
    (∀ Y ⊆ fin' S σ, ∀ Φ, v.B.Reg v.C₁ Y Φ → ∀ f, (∀ x ∈ Y, (fld v.P s.L s.odd).p x f ≤ 1) →
      Jet.D2at (fun t : ℝ => ((v.B.jY (Ωf S σ) v.V0 s.J Y (Φ + t • f) : ℝ) : ℂ)) 0 ∧
      Jet.J (fun t : ℝ => ((v.B.jY (Ωf S σ) v.V0 s.J Y (Φ + t • f) : ℝ) : ℂ)) 0 ≤ Bulk.bY v.β v.ρρ Y) ∧
    (∀ x, ∑ Y ∈ ((fin' S σ).powerset.filter (Conn (Tch s.L))).filter (fun Y => x ∈ Y), Bulk.bY v.β v.ρρ Y ≤
      6 * v.β) :=
  Bulk.prop_15_5 v.fl v.est v.R2 (lev_Ω (Ef S σ) σ) v.sm v.se v.V0n (fun x hx => by
    obtain ⟨h1, _, h3⟩ := mem_mg.1 hx
    refine v.V00 x h1 fun k => child_Q b (S := S) (σ := σ) (i := 0) h3 k) s.J

end VB

end

end FC

end Flow

end ConformalPhi4
