import ConformalPhi4.Point.Correction
import ConformalPhi4.Point.PureFourth

/-! 纯势和附着两项合并。大场只需有界，零场差分扣去常数后为二阶。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Tiling
open Dynamics.Frame Initial EndPoint
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B M : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {r m : ℕ}
variable (F : Dynamics.Frame A g μ C B)
    (hf : ∀ t : ℝ, |t| ≤ 1 → BoundedTest 1 M (fixedTest D t))
    (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ))

include F hf hr in
lemma bare_global (ho : JetRoom P D M m r ε) (n : ℕ) :
    Volume.star A 0 0 (fourthError (bareSeed A g μ n m r) (leadingFour A g μ n m)) ≤
      ENNReal.ofReal (boxPower P (blocks r) * (barePrice D P M m r * ε^2)) := by
  let z := leadingFour A g μ n m
  let E := fourthError (bareSeed A g μ n m r) z
  let X := blocks r
  have he (Y : Finset Blk) (_ : IsPoly P.L 0 Y) (hy : Y ≠ X) : E Y = fun _ => 0 := by
    funext φ
    change Y ≠ blocks r at hy
    simp [E,fourthError,bareSeed,translate,baseUnit,BMS.Unit.pureWeight,hy]
  refine (BMS.Unit.one_polymer (q := none) (r := A.S.rg.t) he).trans ?_
  rw [boxPower_eq,ENNReal.ofReal_mul (boxPower_pos ..).le]
  exact mul_le_mul_of_nonneg_left (bare_jet F hf hr ho n).bound zero_le

def correctionPrice (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :=
  movedPrice D P (bandMass P m M) r (blocks r)

include F hf hr in
lemma price_vectors (n : ℕ) (t : ℝ) :
    ∃ v w : WideSpace A, v.val = fullSeed A g μ n m r t ∧
      w.val = v.val - bareSeed A g μ n m r t ∧
      (|t| ≤ 1 → Anchored.size v ≤ fullPrice D P M m r ∧
        Anchored.starNorm w ≤ correctionPrice D P M m r * ε^2) := by
  by_cases ht : |t| ≤ 1
  · obtain ⟨v,hv,bv⟩ := lift_full F hr n (hf t ht)
    obtain ⟨w,hw,bw⟩ := shifted_correction F hr n (hf t ht)
    exact ⟨v,w,hv,by rw [hv,hw],fun _ => ⟨bv,bw⟩⟩
  obtain ⟨_,R,hR⟩ := Initial.boundedTest_of_compact (fixed_cs D t)
  have hf' : BoundedTest 1 R (fixedTest D t) := ⟨fixed_support D t,hR.2⟩
  obtain ⟨v,hv,_⟩ := lift_full F hr n hf'
  obtain ⟨w,hw,_⟩ := shifted_correction F hr n hf'
  exact ⟨v,w,hv,by rw [hv,hw],fun h => (ht h).elim⟩

def markPrice (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :=
  max (boxPower P (blocks r) * barePrice D P M m r + 17*correctionPrice D P M m r)
    (17*fullPrice D P M m r)

lemma markPrice_nn (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :
    0 ≤ markPrice D P M m r :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 17) (start_pos ..).le).trans (le_max_right ..)

private lemma fourth_sub {E : Type} [AddCommGroup E] [Module ℝ E] (v w : ℝ → E) (z : ℝ) :
    fourthError v z - fourthError w z = fourthError (fun t => v t - w t) z := by
  unfold fourthError
  simp only [smul_add,smul_sub]
  abel

include F hf hr in
theorem mark_estimate (ho : JetRoom P D M m r ε) :
    MarkEstimate A g μ m r (markPrice D P M m r) := by
  intro n
  choose v w h using price_vectors F hf hr n
  have hv (t) := (h t).1
  have hw (t) := (h t).2.1
  refine ⟨fun t => ⟨v t,hv t⟩,?_⟩
  let z := leadingFour A g μ n m
  let e := fourthError v z
  let d := fourthError w z
  have he : e.val = markError A g μ n m r := by
    simp only [e,markError,fourthError,Submodule.coe_add,Submodule.coe_sub,
      Submodule.coe_smul_of_tower,hv,z,leadingFour]
  have he' : (e-d).val = fourthError (bareSeed A g μ n m r) z := by
    have ht : (fun t => (v t - w t).val) = bareSeed A g μ n m r := by
      funext t
      rw [Submodule.coe_sub,hw,sub_sub_cancel]
    rw [show e-d = _ from fourth_sub v w z,← ht]
    simp only [fourthError,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower]
  have hz : |z| ≤ 1 := (leading_bound F hf hr n).trans (by linarith only [ho.1])
  have hd : Anchored.starNorm d ≤ 17*(correctionPrice D P M m r * ε^2) :=
    seminorm_fourth _ hz w fun t ht => ((h t).2.2 ht).2
  have hsize : Anchored.size e ≤ 17*fullPrice D P M m r :=
    seminorm_fourth _ hz v fun t ht => ((h t).2.2 ht).1
  have hp := markPrice_nn D P M m r
  have hp' : 0 ≤ barePrice D P M m r :=
    mul_nonneg zero_le_two (jetFourthPrice_nn (by unfold baseCap; positivity) (gapCap_nn ..)
      (mul_nonneg (by norm_num) (polyPrice_nn ..)))
  have hb : Anchored.starNorm (e-d) ≤ boxPower P (blocks r) * (barePrice D P M m r * ε^2) := by
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (boxPower_pos ..).le (mul_nonneg hp' (sq_nonneg _)))).mp
    rw [Anchored.star_eq,he']
    exact bare_global F hf hr ho n
  rw [← he,Volume.mixed,Volume.star,Volume.large,← Anchored.star_eq,← Anchored.size_eq,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine max_le (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · have h₀ := (map_add_le_add Anchored.starNorm (e-d) d).trans (add_le_add hb hd)
    rw [sub_add_cancel,← mul_assoc,← mul_assoc,← add_mul] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hsize.trans (le_max_right ..)) (sq_nonneg _)

theorem fourth_estimate (D : DCutoff) (U : PairPlan P) (m : ℕ) :
    ∃ E : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {g μ C B : ℝ} {A : D.Dynamics P ε}
      {F : Dynamics.Frame A g μ C B} {ν : Limit.Law} (d : Limit.WardCase F U ν),
      FourthEstimate A g μ d.data.vol m E := by
  obtain ⟨M,_,hf⟩ := fixed_ball D
  obtain ⟨r,hr⟩ := exists_nat_gt ((P.L:ℝ)^m + 2)
  refine ⟨widePrice U ^ m * markPrice D P M m r / 2,?_⟩
  filter_upwards [jetRoom_eventually P D M m r] with ε ho
  intro g μ C B A F ν d
  exact fourth_of_marks d hr.le (markPrice_nn ..) (mark_estimate F hf hr.le ho)

end
end ConformalPhi4.Point
