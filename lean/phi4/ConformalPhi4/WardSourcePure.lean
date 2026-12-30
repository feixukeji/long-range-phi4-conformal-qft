import ConformalPhi4.WardNoisePure
import ConformalPhi4.WardSourceEstimate
import ConformalPhi4.WardCenterUnit

/-! Uniform constants for a centered noise on the uncorrected unit. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg
variable {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)

namespace SourcePlan

def stepRatio (S : SourcePlan P) := 1 + 3*|doubleRate P S.K₂ S.C₂|/S.β

lemma ratio_pos (S : SourcePlan P) : 0 < S.stepRatio := by
  have := S.bp
  unfold stepRatio; positivity

structure Small (S : SourcePlan P) (ε : ℝ) : Prop where
  radius : S.stepRatio*ε ≤ 1/2
  ratio : P.starCost * ε^(9/4:ℝ) ≤ 1

lemma small_eventually (S : SourcePlan P) : ∀ᶠ ε in 𝓝[>] 0, S.Small ε := by
  filter_upwards [eventually_power_le S.stepRatio (by norm_num : (0:ℝ)<1/2) one_pos,
    eventually_power_le P.starCost one_pos (by norm_num : (0:ℝ)<9/4)] with ε ha hb
  exact ⟨by simpa using ha,by simpa using hb⟩

include R H hK in
lemma Ready.gate :
    (totalCost P.L A.S.rg.h A.S.rg.t (2*P.κ) S.K₂ S.C₂ (D.center P.L ε) K 1).2 ≤
      ENNReal.ofReal (S.stepRatio*ε*S.β/3) := by
  have ht := H.double_rate R.small n hK K S.cp S.kp
  simp only [stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at ht
  simp only [totalCost,norm_one,ENNReal.ofReal_one,one_mul]
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show S.stepRatio*ε*S.β/3 = (S.β/3 + |doubleRate P S.K₂ S.C₂|)*ε by
    unfold stepRatio; field_simp [S.bp.ne']]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_left (div_nonneg S.bp.le (by norm_num)))) A.S.small.range.1.le

def mass (P : Plan N) := (P.L:ℝ)^5 * 2

def purePrice (S : SourcePlan P) :=
  4 * StepLine.extractPrice P.K₀ S.CL S.es S.er *
    (isolatedPrice P.L * (S.C₂*P.A) + 16 * price P.L * S.stepRatio * (S.K₂ * (mass P + mass P))) +
    S.bothPrice * mass P

lemma pure_pos (S : SourcePlan P) : 0 < S.purePrice := by
  have := P.kp
  have := P.Ap
  have := S.hp
  have := S.sp
  have := S.rp
  have := S.cp
  have := S.kp
  have := S.ratio_pos
  have := S.both_pos
  have := price_pos P.odd
  have := zero_lt_one.trans P.L1
  unfold purePrice StepLine.extractPrice mass isolatedPrice; positivity

variable (hs : S.Small ε) (hy₀ : y.lev = 0)
  (hpure : values k = A.Pure y (A.physicalWeight g m n))
  {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b) (hmean : ∫ ζ, (r ζ:ℂ) ∂A.J.M.P = 0)

include R H hs hy₀ hpure in
lemma pure_input :
    Volume.large A 0 0 (2*P.κ) (values k) ≤ ENNReal.ofReal (mass P) ∧
    mixedInput k P.L A.S.rg.h A.S.rg.t (2*P.κ) ≤ ENNReal.ofReal (mass P + mass P) := by
  have hgood := H.physical_good R.small n (Wick.single_poly P.L hy₀)
  have hx : 0 ≤ A.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hf := BMS.Unit.pure_cost (L := P.L) hgood A.radius_pos.le (.inl rfl)
    (q := some (2*P.κ)) (by simpa using (mul_pos two_pos P.κp).le)
  have ht := BMS.Unit.pure_cost (L := P.L) hgood hx (.inr rfl) (q := none) (by simp)
  have hw : polymerWeight P.L 0 {y} * 2^({y} : Finset Blk).card = ENNReal.ofReal (mass P) := by
    simp [polymerWeight,mass,ENNReal.ofReal_mul (show (0:ℝ) ≤ (P.L:ℝ)^5 by positivity)]
  rw [hw] at hf ht
  have hf' : Volume.large A 0 0 (2*P.κ) (values k) ≤ ENNReal.ofReal (mass P) := hpure.symm ▸ hf
  have ht' : star A 0 0 (values k) ≤ ENNReal.ofReal (mass P) := hpure.symm ▸ ht
  refine ⟨hf',?_⟩
  have hu : 0 ≤ mass P := by unfold mass; positivity
  rw [ENNReal.ofReal_add hu hu]
  exact add_le_add ht' ((mul_le_of_le_one_left zero_le
    (ENNReal.ofReal_le_one.mpr (A.S.ratio.trans hs.ratio))).trans hf')

include R H T hK hk hy hs hy₀ hpure hr hmean in
theorem pure_star :
    star A 1 10 (response T r) ≤
      ENNReal.ofReal (4 * StepLine.extractPrice P.K₀ S.CL S.es S.er) *
        (ENNReal.ofReal (isolatedPrice P.L * b * (S.C₂*P.A*ε)) +
        ENNReal.ofReal (16*(b*price P.L)*(S.stepRatio*ε)) *
          (ENNReal.ofReal S.K₂ * ENNReal.ofReal (mass P + mass P))) := by
  obtain ⟨⟨_,hQ⟩,⟨_,_,_,hQ'⟩,h₀,hS⟩ := R.orbit A
  obtain ⟨hs₀,hf,ht⟩ := bulk_finite H R.small hK
  obtain ⟨h₁,h₂⟩ := R.gates H hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hoff (X) (hx : X ≠ {y}) : (k X).toFun = fun _ => 0 :=
    (congrFun hpure X).trans (pure_off (A := A) hx)
  have hat : (k {y}).toFun = A.physicalWeight g m n y :=
    (congrFun hpure _).trans (pure_at (A := A))
  refine (pure_response (L := P.L) (e := ε) hQ (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
    T (H.couplings R.small n) hQ' hr A.S.pos hd A.double_scale hs₀ hk.2.1.1 (hk.off hy)
    hf hk.2.2.1 ht hk.2.2.2 S.large S.bp S.root h₀ hS P.κp.le (by norm_num : (0:ℝ) ≤ 1/64)
    (by norm_num) (H.adm n) P.kp S.hp S.sp S.rp S.budget h₁ h₂ hy₀ hoff (congrFun hat)
    hmean S.cp (mul_pos S.ratio_pos A.S.small.range.1) hs.radius (R.gate H hK)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (ENNReal.ofReal_le_ofReal ?_)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pure_input R H hs hy₀ hpure).2 zero_le) zero_le)) zero_le
  have := hr.nn
  rw [mul_assoc S.C₂]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left A.S.range.2 S.cp.le)
    (by unfold isolatedPrice; positivity)

include R H T hK hk hy hs hy₀ hpure hr hmean in
theorem pure_mix :
    mixed A 1 P.κ (response T r) ≤ ENNReal.ofReal (S.purePrice*b*ε) := by
  have hk₀ := P.kp
  have ha := P.Ap
  have hc := S.hp
  have hsp := S.sp
  have her := S.rp
  have hcp := S.cp
  have hkp := S.kp
  have hratio := S.ratio_pos
  have hpos := S.both_pos
  have hpr := price_pos P.odd
  have hmass : 0 ≤ mass P := by unfold mass; positivity
  have his : 0 ≤ isolatedPrice P.L := by unfold isolatedPrice; positivity
  have hb := hr.nn
  have he := A.S.small.range.1
  have he' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hx : 0 < StepLine.extractPrice P.K₀ S.CL S.es S.er := by
    unfold StepLine.extractPrice; positivity
  unfold mixed purePrice
  refine max_le ?_ ?_
  · refine (polymerNorm_weight_mono (L := P.L) (i := 1) (by norm_num : (0:ℝ) ≤ 10)
      (fun X => zeroFieldNorm A.S.rg.t (response T r X))).trans
      ((pure_star R H T hK hk hy hs hy₀ hpure hr hmean).trans ?_)
    rw [← ENNReal.ofReal_mul hkp.le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul,add_mul]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
    ring
  · have hf := (R.costs H T hK hk hy hr).1
    refine (mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left
      (pure_input R H hs hy₀ hpure).1 zero_le)) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul,add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith)
      (by positivity)).trans_eq (by ring)

end SourcePlan
end
end ConformalPhi4.Volume
