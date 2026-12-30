import ConformalPhi4.Point.ClusterStart

/-! 同簇小移动。将场值之差除以三倍移动距离，再将所得线性泛函
与其余普通场值一次作乘积估计，控制任意阶标记的备用权。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Limit Classical Dynamics FSp
open Dynamics.Frame EndPoint
set_option maxHeartbeats 2700000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {X : Finset Blk}
  {n : ℕ} {F : Dynamics.Frame A g μ C B} {s : Finset (Fin n)} {i : Fin n}
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

lemma clusterTotal_nn (A : D.Dynamics P ε) (n : ℕ) : 0 ≤ clusterTotal A n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => clusterCost_nn ..

lemma cluster_linear (F : Dynamics.Frame A g μ C B) (hX : IsPoly P.L 0 X) (hN : X.card ≤ n)
    (l : s → VX →L[ℝ] ℂ) (hl : ∀ i φ, ‖l i φ‖ ≤ directionNorm A.S.rg.σ A.S.rg.hσ X φ)
    {a : ℝ} (ha : 0 < a) :
    Volume.large A 0 1 P.κ
      (pin A X (a • densityMark A g μ X (fun φ => ∏ i, l i φ))) ≤
        ENNReal.ofReal (a * clusterTotal A n) := by
  have hr (i) : Regular (fun φ => l i φ) := Regular.of_comp (f := id) (l i) (hl i) contDiff_id
  let u := fun φ => ∏ i, l i φ
  have hu (φ) : fieldJet A.S.rg.h u φ ≤
      ENNReal.ofReal ((directionNorm A.S.rg.σ A.S.rg.hσ X φ + A.S.rg.h)^s.card) := by
    refine (fieldJet_prod_le (h_positive A).le univ (fun i _ => hr i) φ).trans ?_
    have h := prod_le_prod' (s := univ)
      (fun i _ => linear_jet (l i) (hl i) (h_positive A).le φ)
    rw [prod_const,card_univ,Fintype.card_coe] at h
    rw [ENNReal.ofReal_pow (add_nonneg (apply_nonneg _ _) (h_positive A).le)]
    exact h
  obtain ⟨h₁,h₂⟩ := allMonomial_cost F.critical F.small.1.1 hX (Regular.prod univ (fun i _ => hr i)) hu
  let w := densityMark A g μ X u
  have hb : polymerWeight P.L 1 X * fieldNorm A.S.rg.h P.κ w ≤ ENNReal.ofReal (clusterTotal A n) := by
    refine (mul_le_mul_of_nonneg_left h₂ zero_le).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal
      (cluster_le A (show s.card ≤ n by simpa using card_le_univ s) hN)))
    have hp := h_positive A
    have := highCost_nn A s.card
    rw [clusterCost,ENNReal.ofReal_mul (by positivity)]
    simp [polymerWeight,allMonoCost]
  have hs : fieldNorm A.S.rg.h P.κ (a • w) ≤ ENNReal.ofReal a * fieldNorm A.S.rg.h P.κ w := by
    obtain ⟨K,hK⟩ := (show Regular w from h₁)
    have hh := fieldNorm_smul_le A.S.rg.h P.κ a K
    rw [Real.norm_eq_abs,abs_of_pos ha] at hh
    rw [← hK]
    exact hh
  rw [ENNReal.ofReal_mul ha.le]
  refine (pin_cost (a • w)).trans ((mul_le_mul_of_nonneg_left hs zero_le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb zero_le

lemma cluster_difference (F : Dynamics.Frame A g μ C B) (hX : IsPoly P.L 0 X) (hN : X.card ≤ n)
    (x z : Fin n → E3) (β : s → X) (hi : i ∈ s) (he : ∀ j, j ≠ i → z j = x j)
    (hx : ∀ j : s, x j ∈ cube (β j).val.pos) (hz : ∀ j : s, z j ∈ cube (β j).val.pos)
    (hp : 0 < ‖euclid (x i) - euclid (z i)‖) :
    Volume.large A 0 1 P.κ (rawBlock A g μ X x β - rawBlock A g μ X z β) ≤
      ENNReal.ofReal (3 * ‖euclid (x i) - euclid (z i)‖ * clusterTotal A n) := by
  let b : s := ⟨i,hi⟩
  let l := fun j : s => pointLinear (A.trace_bound hX.2) (β j) (zeroIndex 2) ⟨x j,hx j⟩
  let m := fun j : s => pointLinear (A.trace_bound hX.2) (β j) (zeroIndex 2) ⟨z j,hz j⟩
  let a := 3 * ‖euclid (x i) - euclid (z i)‖
  have ha : 0 < a := by unfold a; positivity
  let q := Function.update l b (a⁻¹ • (l b - m b))
  have hq (j : s) (φ) : ‖q j φ‖ ≤ directionNorm A.S.rg.σ A.S.rg.hσ X φ := by
    by_cases hj : j = b
    swap
    · rw [show q j = l j from Function.update_of_ne hj ..]
      exact pointLinear_bound _ _ _ _ _
    rw [hj,show q b = _ from Function.update_self ..,ContinuousLinearMap.smul_apply,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha]
    change ‖(Wick.evaluate (β b) (x b) φ : ℂ) - (Wick.evaluate (β b) (z b) φ : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hn : ‖x b-z b‖ ≤ ‖euclid (x i)-euclid (z i)‖ := by rw [← map_sub]; exact toLp_ge _
    unfold a
    rw [mul_right_comm]
    exact (BMS.Spatial.value_lip φ (β b) (hx b) (hz b)).trans (mul_le_mul_of_nonneg_left hn
      (mul_nonneg (by norm_num) (apply_nonneg _ _)))
  have hu (φ : VX) : (∏ j, l j φ) - (∏ j, m j φ) = a • ∏ j, q j φ := by
    have hh : ∏ j ∈ univ.erase b, m j φ = ∏ j ∈ univ.erase b, l j φ := by
      refine prod_congr rfl fun j hj => ?_
      change (Wick.evaluate (β j) (z j) φ : ℂ) = (Wick.evaluate (β j) (x j) φ : ℂ)
      rw [he j (fun h => (mem_erase.mp hj).1 (Subtype.ext h))]
    have heq : ∏ j ∈ univ.erase b, q j φ = ∏ j ∈ univ.erase b, l j φ :=
      prod_congr rfl fun j hj => by rw [show q j = l j from Function.update_of_ne (mem_erase.mp hj).1 ..]
    rw [← mul_prod_erase _ (fun j => l j φ) (mem_univ b),
      ← mul_prod_erase _ (fun j => m j φ) (mem_univ b),
      ← mul_prod_erase _ (fun j => q j φ) (mem_univ b),hh,heq,← sub_mul,← smul_mul_assoc,
      show q b = _ from Function.update_self ..,ContinuousLinearMap.smul_apply,
      smul_inv_smul₀ ha.ne',ContinuousLinearMap.sub_apply]
  refine le_trans (le_of_eq (congrArg (Volume.large A 0 1 P.κ) ?_)) (cluster_linear F hX hN q hq ha)
  funext Y
  by_cases hY : Y = X
  · subst Y
    rw [Pi.sub_apply,rawBlock,rawBlock,pin_self,pin_self,pin_self]
    funext φ
    change (∏ j, l j φ) * _ - (∏ j, m j φ) * _ = a • ((∏ j, q j φ) * _)
    rw [← sub_mul,hu,smul_mul_assoc]
  rw [Pi.sub_apply,rawBlock,rawBlock,pin_off _ hY,pin_off _ hY,pin_off _ hY]
  funext φ
  simp

end
end ConformalPhi4.Point
