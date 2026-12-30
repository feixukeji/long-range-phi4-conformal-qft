import ConformalPhi4.WardMassSum

/-! Calibrate the physical mass coordinate against the same one-shell
Wick probe. All smallness thresholds precede the trajectory. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ConformalPhi4.Abstract
noncomputable section

lemma Sample.quadratic_scaled {ε a b d : ℝ} {r y : ℕ → ℝ} {m : ℝ}
    (u : Sample .quadratic ε r m) (ha : 0 < a) (hb : 0 < b)
    (he : u.M * (u.C*ε^(1/4:ℝ)) * (∫ x : R3, Real.exp (-‖x‖/u.C)) ≤ a/8)
    (hd : d ≤ b*(a/8))
    (hl : ∀ n, a ≤ ∫ x, u.H n x ^ 2)
    (hy : ∀ n, |y n - b * ∫ x, u.H n x ^ 2| ≤ b*(3*a/8)) :
    Reading .quadratic ε y (b*(a/8)+d) := by
  refine ⟨{ u with scale := b, sp := hb, extra := b*(a/2), identify := ?_, shell := ?_ }⟩
  · intro n
    have herr := (u.error n).trans he
    simp only [Column.weight,Column.gaussian,one_mul] at herr ⊢
    refine (abs_sub_le _ (b * ∫ x, u.H n x ^ 2) _).trans ((add_le_add (hy n) ?_).trans_eq
      (show b*(3*a/8)+b*(a/8) = b*(a/2) by ring))
    rw [← mul_sub,abs_mul,abs_of_pos hb,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left herr hb.le
  intro n
  simp only [Column.weight,Column.gaussian,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl n) hb.le)
  linarith only [hd,mul_le_mul_of_nonneg_left he hb.le,mul_pos hb ha]

end
end ConformalPhi4.Abstract

open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical FSp BMS.Reality BMS.Projection EndPoint BMS.Wick Volume
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {X : Finset Blk} {U : PairPlan P}
  (F : Dynamics.Frame A g m C B)
open Initial MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
  {f : Initial.Test} (b : TestBox f)

open Abstract (Column Sample)
open BMS.Joint
variable {a R M : ℝ} (H : Probe D P f R M a) (law : ProbeLaw A g m)
  (w : GridWindow D U C (chooseBox f H.test.compact) a)
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)

include law hS in
lemma Context.mass_gaussian (n : ℕ)
    (hw : w.cost*ε^(1/2:ℝ) ≤ a/8)
    (he : gridCost D U C (chooseBox f H.test.compact) * (10*errorCap P*ε^2) ≤
      A.S.rg.b * (a/8)) :
    |-(G.bulk floor lin).test H.test.compact 1 n (e A.Stable) -
      A.S.rg.b * ∫ x, probeMean A f n x^2| ≤ A.S.rg.b*(3*a/8) := by
  have h₁ := (G.mass_test floor lin H.test.compact n).trans he
  have h₂ := G.grid_gaussian floor lin _ w hS law n
  refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_ |>.trans_eq
    (show A.S.rg.b*(a/8) + A.S.rg.b*(a/8+a/8) = A.S.rg.b*(3*a/8) by ring))
  rw [← mul_sub,abs_mul,abs_of_pos A.S.rg.bp]
  exact mul_le_mul_of_nonneg_left (h₂.trans (add_le_add hw le_rfl)) A.S.rg.bp.le

def massPrice (D : DCutoff) (U : PairPlan P) (C : ℝ) {f : Initial.Test} (b : TestBox f) :=
  gridCost D U C b * nonmassPrice P

include G floor lin H law hS in
theorem Context.mass_calibration {r l : ℕ}
    (hr : R+2 ≤ (r:ℝ)) (hl : Allowance D U C R M (mass (f ∘ euclid)) a r l)
    (hp : ReadyToSample D U R M (mass (f ∘ euclid)) a (chartPrice D U C f) ε l)
    (hw : w.cost*ε^(1/2:ℝ) ≤ a/8)
    (he : gridCost D U C (chooseBox f H.test.compact) * (10*errorCap P*ε^2) ≤
      A.S.rg.b * (a/8))
    (hd : massPrice D U C (chooseBox f H.test.compact) * bulkDrift P ε ≤ A.S.rg.b * (a/8))
    (hs : tailCharge P D M (localScale D U R M (mass (f ∘ euclid)) l) 1 * ε^(1/4:ℝ) ≤ a/8) :
    Limit.MassCalibration G floor lin := by
  let b := chooseBox f H.test.compact
  let K := massPrice D U C b
  have ha := H.pos
  have hb := A.S.rg.bp
  have hK : 0 ≤ K := mul_nonneg (gridCost_nn D U G.cp b)
    (zero_le_one.trans (nonmassPrice_big P))
  refine ⟨f,H.test.compact,A.S.rg.b*(a/8),K,mul_pos hb (by positivity),hK,?_,
    G.nonmass_test floor lin H.test.compact⟩
  let u := G.calibrated floor law H hr le_rfl hl hp.1 one_pos .quadratic
    (F.readProbe r f H.test.compact .quadratic) (fun _ => by simp) hp.2.1
  refine u.quadratic_scaled ha hb ?_ hd ?_ (fun n =>
    G.mass_gaussian floor lin H law w hS n hw he)
  · let c := localScale D U R M (mass (f ∘ euclid)) l
    change testWeight P D M * (c * ε^(1/4:ℝ)) * (∫ x : R3, Real.exp (-‖x‖/c)) ≤ _
    refine le_trans (le_of_eq ?_) hs
    unfold tailCharge c; ring
  intro n
  have h := H.lower A n .quadratic
  simp only [Initial.integrand,Column.weight,Column.gaussian,one_mul] at h
  exact h

variable (D U C) in
theorem mass_eventually {r l : ℕ}
    (H : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ))
    (hl : Allowance D U C R M (mass (f ∘ euclid)) a r l) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ReadyToSample D U R M (mass (f ∘ euclid)) a (chartPrice D U C f) ε l →
      ∀ {B : ℝ} {A : D.Dynamics P ε} {g m : ℝ} {F : Dynamics.Frame A g m C B}
        (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m),
        ProbeLaw A g m → Limit.MassCalibration G floor lin := by
  let b := chooseBox f H.test.compact
  obtain ⟨w⟩ := grid_window D U C b H.pos
  let k := massPrice D U C b
  let t := tailCharge P D M (localScale D U R M (mass (f ∘ euclid)) l) 1
  have ha := H.pos
  have h : 0 < a/8 := by positivity
  filter_upwards [eventually_power_le w.cost h (by norm_num : (0:ℝ) < 1/2),
    eventually_power_le (gridCost D U C b * (10*errorCap P)) h
      (by norm_num : (2-1/64:ℝ) < 2),
    eventually_power_le (k * (4*P.K+1)) h (by norm_num : (2-1/64:ℝ) < 11/4-1/64),
    eventually_power_le t h (by norm_num : (0:ℝ) < 1/4)]
    with ε hw he hd hs hp B A g m F G floor lin law
  rw [Real.rpow_zero,mul_one] at hw hs
  refine G.mass_calibration floor lin H law w hp.1 hr hl hp hw ?_ ?_ hs
  · rw [Real.rpow_two,mul_assoc,mul_comm (a/8)] at he
    exact he
  rw [mul_assoc,mul_comm (a/8)] at hd
  exact hd

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
