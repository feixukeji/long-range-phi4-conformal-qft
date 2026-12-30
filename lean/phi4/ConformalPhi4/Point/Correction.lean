import ConformalPhi4.Point.DoubleRead
import ConformalPhi4.Point.ShiftPolynomial

/-! 纯权以外的附着项已经是二阶。只在大场项给 ε² 权重，
不把有限但随 m 增长的平移代价纳入红外尾界。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Tiling
open Dynamics.Frame Initial EndPoint
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B M : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {r m : ℕ} {f : Test}
variable (F : Dynamics.Frame A g μ C B)
    (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ))

private lemma lift_wide {X : Finset Blk} {u : Data A} (hx : Δ₀ ∈ X)
    (hu : AtMark A 0 X u) (hs : Volume.star A 0 0 u ≠ ⊤)
    (hl : Volume.large A 0 0 (2*P.κ) u ≠ ⊤) :
    ∃ v : WideSpace A, v.val = u :=
  ⟨⟨u,hu.1,fun Y h => hu.2.1 Y (fun e => h (e hx)),hu.2.2,hl,hs⟩,rfl⟩

def fullPrice (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :=
  startPrice D P (bandMass P m M) r

include F hr in
lemma lift_full (n : ℕ) {t : ℝ} (hf : BoundedTest 1 M (fixedTest D t)) :
    ∃ v : WideSpace A, v.val = fullSeed A g μ n m r t ∧
      Anchored.size v ≤ fullPrice D P M m r := by
  have hX := Initial.blocks_poly P.odd.pos r
  obtain ⟨ha,_,hb,_⟩ := unit_bound F.critical F.small.1.1 F.units n hX
  have hp := (start_pos D P (bandMass P m M) r).le
  have hm : Volume.large A 0 0 (2*P.κ) (fullSeed A g μ n m r t) ≤
      ENNReal.ofReal (fullPrice D P M m r) := by
    rw [fullPrice,startPrice,ENNReal.ofReal_mul
      (show 0 ≤ shiftCost D P.κ (bandMass P m M) r from (Real.exp_pos _).le)]
    exact (move_large 0 ha (fun _ hx => full_reg hf hr A n hx)).trans
      (mul_le_mul_of_nonneg_left hb zero_le)
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  have hs := (star_le_large A h₀ _ _).trans hm
  have hx : Δ₀ ∈ blocks r := Initial.mem_blocks.mpr (by simp)
  obtain ⟨v,hv⟩ := lift_wide hx (shift_support ha _)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)
  refine ⟨v,hv,(ENNReal.ofReal_le_ofReal_iff hp).mp ?_⟩
  rw [Anchored.size_eq,hv]; exact hm

include F hr in
lemma shifted_correction (n : ℕ) {t : ℝ} (hf : BoundedTest 1 M (fixedTest D t)) :
    let X := blocks r
    ∃ v : WideSpace A, v.val = fullSeed A g μ n m r t - bareSeed A g μ n m r t ∧
      Anchored.starNorm v ≤ movedPrice D P (bandMass P m M) r X * ε^2 := by
  intro X
  have hX := Initial.blocks_poly P.odd.pos r
  obtain ⟨h₁,h₂⟩ := correction_cost F hX n
  have hw := (strip_unit (F := F) hX n).error.mark
  have hs := full_star hf hr hw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂) n 0
  have hl := (move_large 0 hw (fun _ hx => full_reg hf hr A n hx)).trans
    (mul_le_mul_of_nonneg_left h₁ zero_le)
  let W := fullSeed A g μ n m r t - bareSeed A g μ n m r t
  let a := movedPrice D P (bandMass P m M) r X * ε^2
  have ha : 0 ≤ a := mul_nonneg (moved_pos _ _ (bandMass_nn P m hf.2.1) _ _).le (sq_nonneg _)
  have hstar : Volume.star A 0 0 W ≤ ENNReal.ofReal a := by
    have hε := A.S.small.range.1
    have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
    have he : ε^(9/4:ℝ) ≤ ε^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num)
    have h₃ := starCost_nn P
    have h₄ : 0 < shiftCost D P.κ (bandMass P m M) r := Real.exp_pos _
    have h₅ := edit_pos P X
    have h₆ := fill_pos P X
    refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add h₂
      (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he h₃) h₄.le)) h₁ zero_le zero_le)) zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (jetPrice_pos P D (bandMass_nn P m hf.2.1)).le]
    unfold a movedPrice X
    congr 1
    ring

  have hx : Δ₀ ∈ blocks r := Initial.mem_blocks.mpr (by simp)
  obtain ⟨v,hv⟩ := lift_wide hx (shift_support hw (allShift A n m (fixedTest D t)))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hstar)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hl)
  refine ⟨v,hv,(ENNReal.ofReal_le_ofReal_iff ha).mp ?_⟩
  rw [Anchored.star_eq,hv]; exact hstar

lemma seminorm_fourth {E : Type} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E)
    {z b : ℝ} (hz : |z| ≤ 1) (w : ℝ → E) (h : ∀ t : ℝ, |t| ≤ 1 → p (w t) ≤ b) :
    p (fourthError w z) ≤ 17*b := by
  unfold fourthError
  refine (map_add_le_add _ _ _).trans ?_
  refine (add_le_add (map_sub_le_add _ _ _) le_rfl).trans ?_
  rw [map_smul_eq_mul,map_smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₀ : |6+z| ≤ 7 := by linarith [abs_add_le (6:ℝ) z,show |(6:ℝ)| = 6 by norm_num]
  refine (add_le_add (add_le_add (map_add_le_add _ _ _) (mul_le_mul_of_nonneg_left
    (map_add_le_add _ _ _) (abs_nonneg _))) (mul_le_mul h₀ (h 0 (by norm_num))
      (apply_nonneg _ _) (by norm_num))).trans ?_
  norm_num
  linarith only [h 1 (by norm_num),h (-1) (by norm_num),h (1/2) (by norm_num),
    h (-(1/2)) (by norm_num)]

end
end ConformalPhi4.Point
