/-
命题 15.10：合成。`V(ρ) = E[Σ h + (g₀/2) Σ en + x]`，`V(ρ) ≤ θ V(ρ⁺) + R`。
-/
import ConformalPhi4.EnN

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

/-- 平凡的截断函数，只用来定义各个量。 -/
noncomputable def K1 (s : SD) (z : E3) (hz : ‖z‖ ≤ s.Mc) (w : ℝ) (hw : (s.L : ℝ) ^ (s.J + 1) ≤ w) : SD.Cut s where
  a := one1
  b := 0
  z := z
  r₂ := -(10 * (s.L : ℝ) ^ (s.J + 1) + 2)
  w := w
  ab x := by show (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1; norm_num
  b1 x h := absurd h one_ne_zero
  a_out x _ := rfl
  a_bd l _ x _ := by
    rw [one_mul]
    have hw : 0 < w := (pwp s).trans_le hw
    rcases l with _ | ⟨ν, l⟩
    · show |(1 : ℝ)| ≤ _; simp
    · rw [pw_one1]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  b_bd := Bdd.zero zero_le_one (inv_nonneg.2 ((pwp s).trans_le hw).le)
  w1 := hw
  big := by linarith

noncomputable def K0 (s : SD) : SD.Cut s := K1 s 0 (by rw [norm_zero]; exact Nat.cast_nonneg _) _ le_rfl

variable {s : SD} (v : VB s) (b : Sm) (W : ((s.alg b).C → Yc) → ℝ≥0∞) (z : Pos)

/-- `V(ρ)`。 -/
noncomputable def Vq (ρ : ℕ) : ℝ := ∫ σ, hh b (K0 s) W (InR s.L z ρ) σ ∂(νW b W) + v.g₀ / 2 * ∫ σ, ee b (K0 s) (InR s.L z ρ) σ ∂(νW b W) +
  ∫ σ, (xR (St b (K0 s)) σ z ρ : ℝ) ∂(νW b W)

/-- 四次的余项（原来的噪声）。 -/
noncomputable def T4 (w : ℝ) (ρ : ℕ) : ℝ := ∫ σ, sE b (K0 s) (InR s.L z ρ) (fun c y => w⁻¹ ^ 4 * ((s.L : ℝ) ^ (3 * c.1.lev))⁻¹ * s.D.om s.L (s.N + 2) c.1 y.1 ^ 4) σ ∂(νW b W)

/-- 四次的余项（最粗的场）。 -/
noncomputable def B4 (b : Sm) (z : Pos) (ρ : ℕ) : ℝ := ∑ P ∈ s.Cs.filter (InR s.L z ρ), (((s.L : ℝ) ^ s.J) ^ 7)⁻¹ * s.bQ b P ^ 4

/-- 大涨落的系数。 -/
noncomputable def kq (v : VB s) : ℝ := cg 0 (K0 s) * (2 * qϱ s / lam s + p2 s) + 2 * v.A₀ * c4 s * p2 s

/-- 小的系数之和。 -/
noncomputable def κκ (v : VB s) : ℝ := (c3 v + kq v) * (s.L : ℝ) ^ 6 + 5 * 247 ^ 3 * (18 * (s.L : ℝ) ^ 3 / (s.ϱ ^ 2 * lam s) + 9 * ((s.L : ℝ) ^ 3 / s.ϱ ^ 2) * (2 * qϱ s / lam s + p2 s) * (s.L : ℝ) ^ 6 +
  32 * (s.L : ℝ) ^ 6 / (s.Am ^ 4 * v.g₀) + ((s.L : ℝ) ^ 3)⁻¹)

/-- 环的系数。 -/
noncomputable def Ca (v : VB s) : ℝ := 1 + 2 * cg 0 (K0 s) / lam s + 256 * v.A₀ / v.g₀

/-- 小参数的条件。 -/
structure SM (v : VB s) : Prop where
  N1 : 1 ≤ s.N
  hAm : 2 * (CB s.L s.N * s.ϱ) ≤ s.Am
  hC : CReg v.P v.A₀ (s1 s + c1 s) (CNw (n1 s.D.ρ) (SD.Ce s.N) s.L s.N * s.ϱ) ≤ v.C₁
  hκ : κκ v ≤ 1 / 4
  hD : ∃ d₀, ∀ d ∈ s.Ds, d = d₀

/-- 余项。 -/
noncomputable def Rq (w : ℝ) (ρ : ℕ) (δ : ℝ) : ℝ := (nJ s ρ + (cg 0 (K0 s) + 5 * 247 ^ 3 * (s.L : ℝ) ^ 3) * Bs (s := s) b z ρ + 2 * v.A₀ * c4 s * B4 (s := s) b z ρ + Dt s + δ) * Z0 b W +
  2 * v.A₀ * c4 s * T4 b W z w ρ

lemma cg_const (K : SD.Cut s) : cg b K = cg 0 (K0 s) := by
  have h1 : ∀ (b : Sm) (K : SD.Cut s), (SD.cpt K b).Hg = 216 * n1 s.D.ρ / s.D.ig := fun _ _ => rfl
  have h2 : ∀ (b : Sm) (K : SD.Cut s), (SD.cpt K b).HQ (SD.Ce s.N) = 576 * n1 s.D.ρ * SD.Ce s.N * (s.L : ℝ) ^ 2 / s.D.ig := fun _ _ => rfl
  have h3 : ∀ (b : Sm), (s.alg b).L = s.L := fun _ => rfl
  rw [cg, cg, CGg, CGg, h1, h1, h2, h2, h3, h3]

variable {v b W z} (hW : Wt W) (hle : ∀ σ, W σ ≤ v.W0 b σ)

lemma CB_nonneg : 0 ≤ CB s.L s.N := by
  have h1 : 0 < CΦ s.L s.N := CΦ_pos (A := s.alg 0) (N := s.N)
  unfold CB; have := s.L0; positivity

lemma SM.Am0 (S : SM v) : 0 ≤ s.Am := by
  have h1 := CB_nonneg (s := s); have h2 := s.ϱ1; have h3 := S.hAm
  have : 0 ≤ CB s.L s.N * s.ϱ := mul_nonneg h1 (by linarith)
  linarith

include hW in
lemma xR_ν (K : SD.Cut s) (ρ : ℕ) : Integrable (fun σ => (xR (St b K) σ z ρ : ℝ)) (νW b W) := by
  haveI := νW_fin b hW
  have hm : Measurable fun σ => (xR (St b K) σ z ρ : ℝ) := by
    have e : (fun σ => (xR (St b K) σ z ρ : ℝ)) = fun σ => ∑ j ∈ Finset.Icc 1 s.J, ∑ a ∈ bxP s.L j z ρ, {σ | a ∈ Ωf (St b K) σ j}ᶜ.indicator (fun _ => (1 : ℝ)) σ := by
      funext σ
      rw [xR]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [XB, Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl
    rw [e]
    exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun a _ => measurable_const.indicator (Om_ms b K j a).compl
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ j ∈ Finset.Icc 1 s.J, ((bxP s.L j z ρ).card : ℝ)) (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), xR]
  push_cast
  exact Finset.sum_le_sum fun j _ => by exact_mod_cast Finset.card_filter_le _ _

end

end FC

end Flow

end ConformalPhi4
