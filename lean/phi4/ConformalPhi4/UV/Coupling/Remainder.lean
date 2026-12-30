import ConformalPhi4.UV.Coupling.Charge

/-! 真正轨道的单个 R 因子。在任意背景和任意混合方向下，
放在同一概率空间后给出统一可积的差值控制。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k j n : ℕ}

local notation "V" => BMS.Field 6 (show 2 ≤ 6 by decide) X
local notation "rX" => restrictSmooth 6 (show 2 ≤ 6 by decide) X

lemma reg_enlarge (P : Plan N) (ζ : Sm) (φ : V) :
    largeReg P.κ (rX ζ + φ) ≤ G P X ζ * largeReg (2*P.κ) φ := by
  refine (largeReg_add_le P.κp.le _ _).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  have hn : 0 ≤ gradientEnergy (rX ζ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp
  exact mul_le_mul_of_nonneg_right (by linarith [P.κp]) hn

def jetGap (O : Orbit P ε) (k : ℕ) (φ : V) (v : Fin j → V) (ζ : Sm) :=
  iteratedFDeriv ℝ j ((O.x k).R X) (rX (linked O k ζ) + φ) v -
  iteratedFDeriv ℝ j ((O.x k).R X) (rX ζ + φ) v

lemma price_nonneg (O : Orbit P ε) (j : ℕ) : 0 ≤ mixedPrice O.S.rg.h (remCost O) j := by
  have hh := O.hpos
  have hb := remCost_nn O
  unfold mixedPrice endPrice jetPrice
  positivity

theorem jetGap_le (ht : O.Ten) (hx : IsPoly P.L 0 X) (k : ℕ) (hj : j ≤ 9)
    (φ : V) (v : Fin j → V) (hv : ∀ i, directionNorm 6 (show 2 ≤ 6 by decide) X (v i) ≤ O.S.rg.h)
    (ζ : Sm) :
    ‖jetGap O k φ v ζ‖ ≤ mixedPrice O.S.rg.h (remCost O) j *
      largeReg (2*P.κ) φ * weightedDefect O X k ζ := by
  have hu := ht.adm k
  obtain ⟨K,hK⟩ := hu.regular X hx
  have he : Order.fieldNorm 10 O.S.rg.h P.κ K ≤ ENNReal.ofReal (remCost O) := by
    rw [hK]
    exact (le_polymerNorm P.odd.pos le_rfl hx
      (fun Y => Order.fieldNorm 10 O.S.rg.h P.κ ((O.x k).R Y))).trans hu.activity
  have hh := full_diff K O.hpos P.κp.le (remCost_nn O) he hj
    (rX ζ + φ) (rX (linked O k ζ) + φ) v hv
  erw [add_sub_add_right_eq_sub,← map_sub,hK] at hh
  have hz := add_le_add (reg_enlarge P ζ φ) (reg_enlarge P (linked O k ζ) φ)
  have hp := price_nonneg O j
  have hh₁ := mul_le_mul_of_nonneg_right (charge_sum O X k ζ) hp
  have hh₂ := mul_nonneg (sum_nonneg (s := X) fun x _ => charge_pos O k x ζ) hp
  refine hh.trans ((mul_le_mul hh₁ hz (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hh₂).trans_eq ?_)
  unfold weightedDefect
  ring

/-- 在固定的大小上限 n 内，余项因子的九阶方向差有对根一致的
L¹ 上界。δ 在聚合物、背景和方向之前选取。 -/
theorem mixed_average (ht : O.Ten) (h : Higher O) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (n : ℕ) (hi : j ≤ 9) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ X, IsPoly P.L 0 X → X.card ≤ n →
      ∀ φ : BMS.Field 6 (by decide) X, ∀ v : Fin j → BMS.Field 6 (by decide) X,
      (∀ i, directionNorm 6 (by decide) X (v i) ≤ O.S.rg.h) →
      ∃ b : Sm → ℝ, Integrable b J.M.P ∧ (∀ ζ, ‖jetGap O k φ v ζ‖ ≤ b ζ) ∧
        (∫ ζ, b ζ ∂J.M.P) ≤ δ * largeReg (2*P.κ) φ := by
  let c := mixedPrice O.S.rg.h (remCost O) j
  have hc : 0 ≤ c := price_nonneg O j
  have hh := (defectBound_zero O J n).const_mul c
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const hd,eventually_gt_atTop 0] with k hk hk' X hx hn φ v hv
  obtain ⟨ha,hb⟩ := weightedDefect_bound h hj hg hk'.ne' hx.2 hn
  refine ⟨fun ζ => c * largeReg (2*P.κ) φ * weightedDefect O X k ζ,ha.const_mul _,
    jetGap_le ht hx k hi φ v hv,?_⟩
  rw [integral_const_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb hc).trans hk) (Real.exp_pos _).le

end
end ConformalPhi4.Flow.FC.UV.Coupling
