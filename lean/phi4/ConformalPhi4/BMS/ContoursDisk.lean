import ConformalPhi4.BMS.ContoursAdmissible

/-! 辅助路径的 B11 圆盘。真空项也分别保留二次和三次系数。 -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical Stability
open private PotentialEstimate.scale PotentialEstimate.scale_one PotentialEstimate.cost
  from ConformalPhi4.BMS.Potential
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
attribute [local irreducible] Readout.count Stability.rcount

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {l : Blk}
    {K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η r R S C : ℝ} {star : Bool} {z : ℂ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}

lemma cap_le (n : ℕ) (K₁ A : ℝ) : cap n (control K₁ A) ≤ cap n K₁ := by
  have hp := zero_lt_one.trans_le (PotentialEstimate.scale_one n (le_max_left 1 K₁))
  unfold cap
  apply inv_anti₀ hp
  unfold PotentialEstimate.scale PotentialEstimate.cost
  gcongr
  exact geK ..

def mult (star : Bool) (d : ℝ) := if star then (1 : ℝ) else d

lemma Fits.amount_le (H : Fits star d η z r) (hd : d ∈ Set.Ioc (0:ℝ) 1) :
    amount d η z ≤ powers r * mult star d := by
  have hp := hd.1
  have hr := H.pos
  have hu : ‖z‖^2*d^2 ≤ r^2 * mult star d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) H.first 2) (by unfold mult; split <;> positivity))
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_two]
    cases star
    · simp only [mult,tilt,Bool.false_eq_true,if_false]
      rw [← Real.rpow_add_one hp.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by norm_num)
    · simp only [mult,tilt,if_true,mul_one]
      exact Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by norm_num)
  have hv : ‖z‖^3*d^(11/4-η) ≤ r^3 * mult star d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right H.cube (by unfold mult; split <;> positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases star
    · simp only [degree,mult,Bool.false_eq_true,if_false]
      rw [← Real.rpow_add_one hp.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by linarith)
    · simp [degree,mult]
  unfold powers
  rw [add_mul, add_mul]
  exact add_le_add (le_add_of_nonneg_of_le (by unfold mult; split <;> positivity) hu) hv

def vq (L : ℕ) (K₁ : ℝ) := 108 * Readout.sectionCost L K₁ 4
def vr (L : ℕ) (K₁ S : ℝ) :=
  rcount L * (8 * ((1+K₁+3*K₁^2) * S))
def vacuumCost (L : ℕ) (K₁ S : ℝ) := 1 + Readout.count * (vq L K₁ + vr L K₁ S)

lemma vq_nn (L : ℕ) (h₁ : 0 < K₁) : 0 ≤ vq L K₁ :=
  mul_nonneg (by norm_num) (Readout.sectionCost_nonneg h₁ _ _)
lemma vr_nn (L : ℕ) (h₁ : 0 < K₁) (hS : 0 < S) : 0 ≤ vr L K₁ S :=
  mul_nonneg (rcount_nn L) (by positivity)
lemma vacuumCost_pos (L : ℕ) (h₁ : 0 < K₁) (hS : 0 < S) : 0 < vacuumCost L K₁ S :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg Readout.count_nonneg
    (add_nonneg (vq_nn L h₁) (vr_nn L h₁ hS)))

namespace Setup
variable (H : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u)
local notation "J" => Readout.allowance K₁ K₀ A
include H

lemma coef (X) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (i) :
    ‖stepRCoef L ε D.cov M.P u X i‖ ≤ J * d^(11/4-η) := by
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.tp.le
    (reference_bounds H.ho.pos H.ep).2 4) H.hd.1.le
  have hh := (cap_bounds n (control K₁ A))
  exact all_coefficients H.hn H.ho.pos H.ep H.h₁ H.h₀ H.ha H.hc H.hd
    (ht.trans (H.hsmall.trans (pow_le_one₀ hh.1.le hh.2))) H.hr H.est H.input H.couples.mnorm X hx h8 i

lemma Jpos : 0 < J := Readout.allowance_pos H.h₁ H.h₀ H.ha

lemma wick_le (X) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) :
    ‖wickConstant (ctAt L ε D.cov) (stepRCoef L ε D.cov M.P u X)‖ ≤
      (1+K₁+3*K₁^2) * (J*d^(11/4-η)) := by
  have hb : |ctAt L ε D.cov| ≤ K₁ := by
    rw [ctAt,StepReg.scale_two]
    exact (local_variances H.ho.pos H.ep D le_rfl).2.1
  have hb₂ : ctAt L ε D.cov ^ 2 ≤ K₁^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h := H.coef X hx h8
  have hp := H.h₁
  have hd := H.hd.1
  have hj := H.Jpos
  unfold wickConstant
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  calc
    _ ≤ J*d^(11/4-η) + K₁*(J*d^(11/4-η)) + 3*K₁^2*(J*d^(11/4-η)) := by
      gcongr ?_ + ?_ * ?_ + 3 * ?_ * ?_ <;> apply h
    _ = _ := by ring

lemma vac_block (l : Blk) (W : Finset Blk) (hw : W.card ≤ 8) (z : ℂ) :
    ‖vacuum L ε D.cov M.P u z W l‖ ≤
      (vq L K₁ + vr L K₁ J) * amount d η z := by
  let a := stepRCoef L ε D.cov M.P u
  let b := ctAt L ε D.cov
  let gL : ℂ := ((L:ℝ)^ε:ℝ) * u.g
  let I := ∫ y in cb l, covarianceSection L (scalingDimension ε) D.cov 4 W y
  let Q := 12*gL^2*(I:ℂ)
  let U := fun X : Finset Blk => ∑ _x ∈ X.filter (fun x => up (L := L) x = l), wickConstant b (a X)
  have hj := H.Jpos
  have hd := H.hd.1
  have hp := H.h₁
  have hs := Readout.sectionCost_nonneg hp L 4
  have hi : ‖I‖ ≤ Readout.sectionCost L K₁ 4 := by
    simpa only [I,measureReal_def,cb_vol,ENNReal.toReal_one,mul_one] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cb l) (by simp [cb_vol])
        (fun y _ => Readout.section_bound H.ho.pos H.he.1 hp M 4 W y)
  have hg : ‖gL‖ ≤ 3*d := (local_couplings H.ho.pos H.ep H.he' hd H.hmu H.coup).2.2.2.2.1
  have hq : ‖Q‖ ≤ vq L K₁ * d^2 := by
    unfold Q vq
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real]
    norm_num
    rw [Real.norm_eq_abs] at hi
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2)
      (by norm_num : (0:ℝ) ≤ 12)) hi (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hr : ‖∑ X ∈ FSp.clos L W, U X‖ ≤ vr L K₁ J * d^(11/4-η) := by
    let B := (1+K₁+3*K₁^2) * (J*d^(11/4-η))
    have hb : 0 ≤ B := by unfold B; positivity
    have e (X) (hx : X ∈ FSp.clos L W) : ‖U X‖ ≤ 8*B := by
      obtain ⟨h,h8,_⟩ := (mem_filter.mp hx).2
      refine (norm_sum_le ..).trans ((sum_le_sum (fun _ _ => H.wick_le X h h8)).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans h8) hb
    refine (norm_sum_le ..).trans ((sum_le_sum e).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hc : ((FSp.clos L W).card:ℝ) ≤ rcount L := by
      unfold rcount
      exact Nat.cast_le.mpr (card_clos_le (L := L) hw)
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 8*B)).trans_eq ?_
    unfold vr B; ring
  have hv : vacuum L ε D.cov M.P u z W l = z^2*Q + z^3*(∑ X ∈ FSp.clos L W, U X) := by
    change z^2*Q + z^3*(Q + (∑ X ∈ FSp.clos L W, U X) - Q) = _
    rw [add_sub_cancel_left]
  rw [hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (z^2),norm_mul (z^3),norm_pow,norm_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
    (mul_le_mul_of_nonneg_left hr (by positivity))).trans ?_
  unfold amount
  have h₁ := vq_nn L hp
  have h₂ := vr_nn L hp hj
  linarith only [show 0 ≤ vq L K₁ * (‖z‖^3 * d^(11/4-η)) by positivity,
    show 0 ≤ vr L K₁ J * (‖z‖^2*d^2) by positivity]

lemma vac (l : Blk) (z : ℂ) :
    ‖∑ W ∈ sm L l, vacuum L ε D.cov M.P u z W l‖ ≤ vacuumCost L K₁ J * amount d η z := by
  have ha := amount_nn H.hd.1 η z
  have hb := add_nonneg (vq_nn L H.h₁) (vr_nn L H.h₁ H.Jpos)
  refine (Readout.sm_sum H.ho.pos l (mul_nonneg hb ha)
    (fun W hw => H.vac_block l W ((mem_sm_iff H.ho.pos).mp hw).2.1 z)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha

lemma disk {F : ∀ (_ : Finset Blk) (l : Blk), Activity n σ hσ {l}}
    (hf : ∀ W l (φ : Field σ hσ {l}), vacuum L ε D.cov M.P u z W l + F W l φ =
      counter L ε D.cov M.P u z W φ) (hC : 0 < C) (hS : Sob σ hσ C) (hR : 0 < R)
    (hv : vacuumCost L K₁ J * powers r ≤ Real.log 2)
    (hr : R * powers r ≤ margin n L K₁ J C κ) (hz : Fits star d η z r) :
    ExtractionStable L ε R D.cov u.g u.m (vacuum L ε D.cov M.P u z)
      (fun W i => (F W i).toFun) (fun i => Extract.charge n (width star L ε c d) κ star {i}) := by
  intro l hl
  have ha := hz.amount_le H.hd
  have hpow := powers_pos hz.pos
  have hd := H.hd.1
  have he : amount d η z ≤ powers r := ha.trans
    (mul_le_of_le_one_right hpow.le (by cases star; exact H.hd.2; exact le_rfl))
  refine ⟨(H.vac l z).trans ((mul_le_mul_of_nonneg_left he
    (vacuumCost_pos L H.h₁ H.Jpos).le).trans hv), ?_⟩
  intro w hw
  rw [← ENNReal.ofReal_ofNat (n := 4), Extract.charge_le]
  intro φ hφ
  simp_rw [hf]
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := local_couplings H.ho.pos H.ep H.he' hd H.hmu H.coup
  have hcap := pow_le_pow_left₀ (cap_bounds n (control K₁ A)).1.le (cap_le n K₁ A) 4
  have hd' := ((le_mul_of_one_le_right hd.le (one_le_pow₀ H.L1)).trans H.hsmall).trans hcap
  have hwidth := (H.widths star).1
  have hh : d*(width star L ε c d)^4 ≤ cap n K₁ ^ 4 := by
    refine le_trans ?_ hcap
    unfold cap
    rw [max_eq_right (big K₁ A)]
    exact hwidth.hs
  refine perturbed_exponential_stable (trace_bound_uniform H.hs) hC.le hS H.ho H.ep H.h₁
    M H.Jpos H.hk H.hd hd' hwidth.hp hh h₁ h₂ h₃ H.coef hR.le z w hw φ ?_
  cases star
  · left
    exact (mul_le_mul_of_nonneg_left ha hR.le).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hr hd.le))
  · exact Or.inr ⟨(mul_le_mul_of_nonneg_left he hR.le).trans hr,hφ rfl,(reference_bounds H.ho.pos H.ep).2⟩

end Setup
end
end ConformalPhi4.BMS.Order.Interpolation
