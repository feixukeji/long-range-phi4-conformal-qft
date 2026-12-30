import ConformalPhi4.WardRemainder
import ConformalPhi4.Eps155
import ConformalPhi4.BMSOrbitEst

/-! 固定聚合物权后选取四分之一次幂的预算。 -/

open Filter Topology Finset
namespace ConformalPhi4.Flow

open Tiling Step Bulk

attribute [local irreducible] Dg

set_option maxHeartbeats 600000 in
theorem ward_budget (L : ℕ) {CL cL M₁ : ℝ} (hCL : 0 ≤ CL) (hcL : 0 < cL)
    (hM₁ : 8 * Dg L * (Real.exp 4 * 2 ^ Dg L) ^ 217 ≤ M₁) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), 2 < cL / ε ∧ 2 * Dg L * (K * ε ^ (1/4:ℝ)) ≤ 1 ∧
      ∃ M a, SmallI2 L (CL * ε ^ (1/2:ℝ)) (2 ^ Dg L) (CL * ε ^ (1/4:ℝ))
        (ρR (cL / ε)) M₁ M a (K * ε ^ (1/4:ℝ)) := by
  have hD := one_le_Dg (L := L)
  have hC : (1:ℝ) ≤ 2 ^ Dg L := one_le_pow₀ one_le_two
  generalize hDC : (2:ℝ) ^ Dg L = C at hM₁ hC ⊢
  generalize hDL : (Dg L : ℝ) = D at hM₁ hD ⊢
  have hd := zero_le_one.trans hD
  have hc := zero_le_one.trans hC
  let M := Real.exp 4 * C * M₁ ^ 2 + 4 * (D * (Real.exp 4 * C) ^ 9)
  have hM : 0 ≤ M := by unfold M; positivity
  let U := D * M^8 * CL + D * (D * ((Real.exp 4 * M)^8 * C^8 * CL))
  let V := fun t : ℝ => D * (Real.exp 4 * t)^8 * (C * CL + 3 * (7 * 4^8 * (4/cL)))
  have hU : 0 ≤ U := by unfold U; positivity
  have hV (t) : 0 ≤ V t := by unfold V; positivity
  let A := 2 * (U + V M)
  have hA : 0 ≤ A := mul_nonneg zero_le_two (add_nonneg hU (hV _))
  let K := 1 + 2 * (A + D * A + V (M₁^2))
  have hK : 0 < K := by
    have := hV (M₁^2)
    unfold K
    positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [ev_pow (D * A) (1/4) (by norm_num), ev_pow (2 * D * K) (1/4) (by norm_num),
    self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hcL))] with ε h₁ h₂ h₀ h₃ h₄
  change 0 < ε at h₀
  change ε < 1 at h₃
  change ε < cL / 2 at h₄
  have hR : 2 < cL / ε := (lt_div_iff₀ h₀).mpr (by linarith only [h₄])
  have hr : 0 ≤ ρR (cL / ε) := by
    have : 0 < cL / ε - 1 := by linarith only [hR]
    unfold ρR; positivity
  have hq := Real.rpow_pos_of_pos h₀ (1/4:ℝ)
  have hhalf := Real.rpow_le_rpow_of_exponent_ge h₀ h₃.le (by norm_num : (1/4:ℝ) ≤ 1/2)
  rw [mul_assoc] at h₁
  rw [mul_assoc (2*D)] at h₂
  refine ⟨hR,h₂,M,A * ε ^ (1/4:ℝ),?_⟩
  constructor
  · constructor
    · positivity
    · exact hC
    · positivity
    · exact hr
    · positivity
    · rw [hDL]
      exact le_add_of_nonneg_left (by positivity)
    · rw [hDL]
      have h₅ := ex_le hd hc hCL hcL hM h₀ h₃.le h₄.le
      have hu : D*M^8*(CL*ε^(1/2:ℝ)) + D*(D*((Real.exp 4*M)^8*C^8*(CL*ε^(1/2:ℝ)))) =
          U * ε^(1/2:ℝ) := by unfold U; ring
      rw [hu]
      refine (add_le_add (mul_le_mul_of_nonneg_left hhalf hU) h₅).trans ?_
      change U * _ + V M * _ ≤ _
      rw [← add_mul]
      unfold A
      nlinarith only [mul_nonneg (add_nonneg hU (hV M)) hq.le]
    · rwa [hDL]
  · rwa [hDL]
  · exact le_add_of_nonneg_right (by positivity)
  · rw [hDL]
    refine (add_le_add le_rfl (ex_le hd hc hCL hcL (sq_nonneg M₁) h₀ h₃.le h₄.le)).trans ?_
    change _ + V (M₁^2) * _ ≤ _
    unfold K
    linarith only [hq]
  · rw [hDL]
    linarith only [h₂]

end ConformalPhi4.Flow

namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Bulk ConformalPhi4.Lattice
attribute [local irreducible] Dg

variable {ρ : Mollifier R3} {N : NoiseBasis ρ}

/-- 对实际轨道，一次选择权和常数，适用于所有充分小的 ε 与任意层。 -/
theorem Plan.ward_remainder (P : Plan N) (M₁ : ℝ)
    (hM : 8 * Dg P.L * (Real.exp 4 * 2 ^ Dg P.L) ^ 217 ≤ M₁) :
    ∃ C > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e) (Om : ℕ → Finset (Fin 3 → ℤ))
      (V0 : Blk → Sm → ℝ) (x₀ : Blk) (i : ℕ), Levels P.L Om → x₀ ∈ act Om 0 →
      yv P.L Om x₀ i ∈ mg P.L Om i →
      ∀ (w : localActs O.fldO Om x₀ i) (ω : Finset Blk → ℝ) (n : ℝ),
      InsF O.fldO Om x₀ M₁ i w ω n → 0 < n →
      localBound O.fldO Om x₀ M₁ (i+1)
        (O.bulk.LL Om V0 x₀ i w - O.bulk.LL0 Om V0 x₀ i w) (C * e ^ (1/4:ℝ) * n) := by
  obtain ⟨K,hK,hk⟩ := ward_budget P.L P.bulkCoeff_pos.le P.ext_pos hM
  have hd := zero_lt_one.trans_le (one_le_Dg (L := P.L))
  refine ⟨16 * Dg P.L * (Real.exp 4 * 2 ^ Dg P.L)^8 * K, ?_, ?_⟩
  · exact mul_pos (mul_pos (mul_pos (by norm_num) hd) (by positivity)) hK
  filter_upwards [hk, self_mem_nhdsWithin, ev_pow P.A 1 (by norm_num)] with e he he₀ hA
  change 0 < e at he₀
  rw [Real.rpow_one] at hA
  obtain ⟨hR,hD,M,a,hs⟩ := he
  intro O Om V0 x₀ i h h0 hy w ω n hw hn
  rw [mul_assoc _ K]
  exact LL_rest_weighted O.isFlow (O.est hA) hR h hs (by positivity) hD h0 hy w hw hn

end ConformalPhi4.BMS
