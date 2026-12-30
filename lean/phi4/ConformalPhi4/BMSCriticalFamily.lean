import ConformalPhi4.BMSPlan
import ConformalPhi4.ExpDiff

/-! 以 B0–B12 为唯一分析前提，选取与紫外长度无关的规范临界轨道。 -/
open Filter Topology Set
namespace ConformalPhi4.BMS
open Flow Flow.FC
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ}

namespace Plan
variable (P : Plan N)
abbrev cap := N.drift P.L P.K₀
abbrev K := orbitK N.hi P.K₀ N.K₁
abbrev C := orbitC N.hi P.K₀ N.K₁ P.cap
abbrev coeff (_P : Plan N) := 1 + 3*N.hi/2 * (1 + 6*N.K₁ + 3*N.K₁^2) + N.K₁

theorem L180 : 180 ≤ P.L := by exact_mod_cast (by linarith [P.large] : (180:ℝ) ≤ P.L)
theorem L1 : 1 < (P.L:ℝ) := by linarith [P.large]

structure Small (e : ℝ) : Prop where
  range : e ∈ Ioc 0 (1/5)
  bms : e ≤ P.emax
  orb : SmallK P.L e P.K P.C
  cost : smallBoxCost N.lo N.hi P.CL P.cap P.L e
  h30 : 30 * (N.hi * e) ^ (1/4:ℝ) ≤ P.c
  m : P.C * e ≤ 1

theorem eventually_small : ∀ᶠ e in 𝓝[>] 0, P.Small e := by
  obtain ⟨δ,hδ,h⟩ := exists_smallK P.L P.K P.C P.L1.le
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/5)),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds P.ep),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hδ),
    eventually_smallBoxCost N.lo_pos N.hi P.CL P.cap P.L P.odd.pos,
    eventually_power_le (30 * N.hi ^ (1/4:ℝ)) P.cp (by norm_num : (0:ℝ) < 1/4),
    eventually_power_le P.C one_pos (by norm_num : (0:ℝ)<1)]
    with e he h5 hmax heδ hcost h30 hm
  have he0 : 0 < e := he
  refine ⟨⟨he0,h5⟩,hmax,h e he0 heδ,hcost,?_,?_⟩
  · rw [Real.mul_rpow N.hi_pos.le he0.le, ← mul_assoc]
    simpa only [Real.rpow_zero, mul_one] using h30
  · simpa only [Real.rpow_zero, Real.rpow_one, mul_one] using hm

end Plan

structure Stage (P : Plan N) (e : ℝ) where
  D : CD
  M : N.Model e D
  sm : P.Small e

namespace Stage
variable {P : Plan N} {e : ℝ} (S : Stage P e)
abbrev gbar := NoiseBasis.gbar S.D P.L e

theorem qmax (h : P.Small e) : (P.L:ℝ) ^ e ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le P.L1.le h.bms).trans P.qmax

theorem lower : N.lo * e ≤ S.gbar :=
  (S.M.coupling P.L1 S.sm.range.1 (qmax S.sm)).1

theorem upper : S.gbar ≤ N.hi * e :=
  (S.M.coupling P.L1 S.sm.range.1 (qmax S.sm)).2.1

theorem pos : 0 < S.gbar := (mul_pos N.lo_pos S.sm.range.1).trans_le S.lower

def rg : RG := ⟨6, by decide, P.L, P.odd, e, S.sm.range.1, S.gbar, S.pos, N.K₁, P.K₀, P.CL,
  P.A, P.κ, P.κ', P.c, P.cL, P.es, P.er, 0, P.cw, P.wp⟩

theorem scales : S.rg.Scales N.lo N.hi P.cap :=
  ⟨N.lo_pos, S.lower, S.upper, S.sm.range.2, P.large, qmax S.sm, P.kp, P.Cp, N.kp,
    (mul_nonneg P.kp.le (Real.rpow_nonneg (Nat.cast_nonneg P.L) _)).trans (le_max_left _ _),
    P.kern, P.amp, P.lin, S.sm.cost⟩

theorem budget : S.rg.Budget (refCoef S.D P.L) P.cap P.K P.C := by
  have h := (S.M.coupling P.L1 S.sm.range.1 (qmax S.sm)).2.2
  exact S.scales.budget h.2 (h.1.trans ((le_max_left _ _).trans (le_max_right _ _))) (le_max_left _ _)

theorem width : 30 ≤ S.rg.h := by
  change 30 ≤ P.c * S.gbar ^ (-(1/4):ℝ)
  rw [Real.rpow_neg S.pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos S.pos _)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow S.pos.le S.upper (by norm_num)) (by norm_num)).trans
    S.sm.h30

def par : CPar := ⟨S.rg.h, scalingDimension e, 6, P.κ, fluctuationStrength P.L e P.κ',
  S.width, by unfold scalingDimension; linarith [S.sm.range.2], P.κp.le,
  mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

theorem coupling_range : S.gbar ∈ Ioc 0 (P.A*e) :=
  ⟨S.pos, S.upper.trans (mul_le_mul_of_nonneg_right P.cover S.sm.range.1.le)⟩

theorem shells : ∃ J : ℕ → S.rg.Shell, RG.Normalized J S.D := by
  obtain ⟨J,h⟩ := S.rg.exists_shells S.D (γ := 1/8) (G := P.G) P.vbound
    (S.M.cov S.par P.L P.odd P.L180) (fun d M => by
      have hh := P.est e ⟨S.sm.range.1,S.sm.bms⟩ _ S.coupling_range d M
      exact ⟨hh.1,hh.2.1⟩)
  exact ⟨J,S.M.delta,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩

abbrev path (J : ℕ → S.rg.Shell) (g m : ℝ) :=
  NonAuto.orb (fun k => (J k).flow.f) (N.ℓ ^ e * g - S.gbar, N.ℓ ^ ((3 + e)/2) * m, 0, 0)

structure Critical (J : ℕ → S.rg.Shell) (g m : ℝ) : Prop where
  box : ∀ k, S.rg.size (S.path J g m k) ≤ 1/4
  quartic : ∀ k, |(S.path J g m k).1| ≤ 1/16 * S.rg.a
  mass : ∀ k, |(S.path J g m k).2.1| ≤ P.C * e ^ (2:ℝ)

theorem critical {J : ℕ → S.rg.Shell} (hn : RG.Normalized J S.D) :
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, S.Critical J g (μc g) := by
  have h := S.M.coupling P.L1 S.sm.range.1 (qmax S.sm)
  have gap := hn.gap S.scales.box S.par P.L180 S.sm.range.2 S.M.uok S.M.wok h.2.2.1
  obtain ⟨g₁,g₂,μ,h₁,h₂,hu⟩ := RG.critical J S.budget gap S.sm.orb N.length
  exact ⟨g₁,g₂,μ,h₁,h₂,fun g hg => ⟨(hu g hg).1,(hu g hg).2.1,(hu g hg).2.2⟩⟩

end Stage

/-- 按同一选择顺序得到整个临界族，初值在缩放后的裸坐标中。 -/
theorem criticalFamily_of_BMS (H : BMSEstimates) (ρ : Mollifier R3) :
    ∃ (N : NoiseBasis ρ) (P : Plan N), ∀ᶠ e in 𝓝[>] 0,
      ∃ (S : Stage P e) (J : ℕ → S.rg.Shell), RG.Normalized J S.D ∧
        ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
          ∀ g ∈ Ioo g₁ g₂, S.Critical J g (μc g) := by
  obtain ⟨N,h⟩ := NoiseBasis.exists_basis ρ
  obtain ⟨P⟩ := exists_plan H N
  refine ⟨N,P,?_⟩
  filter_upwards [P.eventually_small] with e he
  obtain ⟨D,hD⟩ := h e he.range
  let S : Stage P e := ⟨D,hD,he⟩
  obtain ⟨J,hJ⟩ := S.shells
  exact ⟨S,J,hJ,S.critical hJ⟩

end
end ConformalPhi4.BMS
