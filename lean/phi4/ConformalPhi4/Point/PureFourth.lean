import ConformalPhi4.Point.ShiftPolynomial
import ConformalPhi4.Point.FullCells

/-! 全带位移后，纯势权的四阶差分有 O(ε²) 的零场误差。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Limit Tiling
open Dynamics.Frame Initial
set_option maxHeartbeats 2600000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B M : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {r m : ℕ}

def polyPrice (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :=
  let s := max 1 (max N.K₁ (jetRadius D (bandMass P m M)))
  (EndPoint.blocks r).card * (couplingPrice P * (10*s^4))

lemma polyPrice_nn (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :
    0 ≤ polyPrice D P M m r := by
  have := couplingPrice_pos P
  unfold polyPrice; dsimp only; positivity

def leadingFour (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) :=
  3/2 * mainCoefficient A g μ n m

variable (F : Dynamics.Frame A g μ C B)
    (hf : ∀ t : ℝ, |t| ≤ 1 → Initial.BoundedTest 1 M (fixedTest D t))
    (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ))

include F hf in
lemma poly_bound (n m r : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖blockPotential A g μ n m r t 0‖ ≤ polyPrice D P M m r * ε := by
  let s := max 1 (max N.K₁ (jetRadius D (bandMass P m M)))
  have h := (full_directions (hf t ht) A n m (EndPoint.blocks r)).trans
    ((le_max_right N.K₁ _).trans (le_max_right (1:ℝ) _))
  rw [blockPotential,zero_add]
  exact (small_potential (F := F) n _ (le_max_left _ _) ((le_max_left ..).trans (le_max_right ..))
    h).trans_eq (by unfold polyPrice; dsimp only; ring)

private lemma five_cost {p : ℝ → ℂ} {d : ℝ} (h : ∀ t : ℝ, |t| ≤ 1 → ‖p t‖ ≤ d) :
    ‖fourthC p‖ ≤ 16*d := by
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left
    (norm_add_le _ _) (norm_nonneg _))) le_rfl).trans ?_
  norm_num
  linarith only [h 1 (by norm_num), h (-1) (by norm_num), h (1/2) (by norm_num),
    h (-(1/2)) (by norm_num),h 0 (by norm_num)]

include F hf hr in
lemma leading_bound (n : ℕ) :
    |leadingFour A g μ n m| ≤ 16*polyPrice D P M m r * ε := by
  rw [leadingFour,← Real.norm_eq_abs,← Complex.norm_real,← potential_five A g μ n hr 0,mul_assoc]
  exact five_cost fun t ht => poly_bound F hf n m r ht

private lemma pow_seven {x : ℂ} {p : ℝ} (hx : ‖x‖ ≤ p) (hp : 56*p ≤ 1) :
    ‖Complex.exp (-x)^7 - 1‖ ≤ 1/4 := by
  rw [← Complex.exp_nat_mul]
  have he : ‖((7:ℕ):ℂ)*(-x)‖ ≤ 7*p := by rw [norm_mul,norm_neg,Complex.norm_natCast]; push_cast; gcongr
  exact (Complex.norm_exp_sub_one_le (he.trans (by linarith))).trans
    ((mul_le_mul_of_nonneg_left he zero_le_two).trans (by linarith))

def baseCap (r : ℕ) := (2:ℝ)^(EndPoint.blocks r).card

def JetRoom (P : Plan N) (D : DCutoff) (M : ℝ) (m r : ℕ) (ε : ℝ) :=
  56 * (polyPrice D P M m r * ε) ≤ 1 ∧
    ε^2 ≤ (1/4 / (baseCap r ^ 7 + 2)) ^ 9

lemma jetRoom_eventually (P : Plan N) (D : DCutoff) (M : ℝ) (m r : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), JetRoom P D M m r ε := by
  have h : 0 < baseCap r := by unfold baseCap; positivity
  apply eventually_nhdsWithin_of_eventually_nhds
  exact ((show Continuous (fun ε => 56 * (polyPrice D P M m r * ε)) by
    fun_prop).continuousAt.eventually_le_const (by simp)).and
    ((show Continuous (fun ε : ℝ => ε^2) by fun_prop).continuousAt.eventually_le_const
      (by simp only [zero_pow (by decide : 2 ≠ 0)]; positivity))

include F hf in
lemma absorb_weight (n m r : ℕ) (ho : JetRoom P D M m r ε) :
    AtZero A.S.rg.t (1/2) ((bareSeed A g μ n m r 0 (EndPoint.blocks r))^7-1) := by
  have hv := (whole_cost F (Initial.blocks_poly P.odd.pos r) n m (fixedTest D 0)).1
  have ht := zero_le_one.trans A.ref_one
  have hd := A.radius_pos
  have hb : 0 < baseCap r := by unfold baseCap; positivity
  have hp : A.S.rg.t / A.S.rg.h ≤ 1/4 / (baseCap r ^ 7 + 2) := by
    by_contra! he
    exact not_lt.mpr ((A.S.ratio.trans F.small.2).trans ho.2)
      (pow_lt_pow_left₀ he (by positivity) (by decide : 9 ≠ 0))
  have hth : A.S.rg.t ≤ A.S.rg.h :=
    (div_le_one hd).mp (hp.trans ((div_le_one (by positivity)).mpr (by linarith [pow_pos hb 7])))
  refine (hv.pow 7 hd.le).near_one ht hd hth ?_ ((le_div_iff₀ (by positivity)).mp hp)
  change ‖(bareSeed A g μ n m r 0 (EndPoint.blocks r) 0)^7 - 1‖ ≤ _
  rw [bare_at]
  exact pow_seven (poly_bound F hf n m r (by norm_num : |(0:ℝ)| ≤ 1)) ho.1

def gapCap (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :=
  2*cellsPrice D P (bandMass P m M) r (EndPoint.blocks r)

lemma gapCap_nn (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :
    0 ≤ gapCap D P M m r := by
  have := cellPrice_pos D P (bandMass P m M) r
  unfold gapCap cellsPrice; positivity

include F hf hr in
lemma bare_gap (n : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    AtZero A.S.rg.t (gapCap D P M m r * ε)
      (bareSeed A g μ n m r t (EndPoint.blocks r) -
        bareSeed A g μ n m r 0 (EndPoint.blocks r)) := by
  have h (s : ℝ) (hs : |s| ≤ 1) :=
    whole_gap F (Initial.blocks_poly P.odd.pos r) (hf s hs) hr n
  have hh := (h t ht).sub (h 0 (by norm_num))
  rw [sub_sub_sub_cancel_right,← two_mul,← mul_assoc] at hh
  exact hh

def barePrice (D : DCutoff) (P : Plan N) (M : ℝ) (m r : ℕ) :=
  2*jetFourthPrice (baseCap r) (gapCap D P M m r) (16*polyPrice D P M m r)

include F hf hr in
theorem bare_jet (ho : JetRoom P D M m r ε) (n : ℕ) :
    AtZero A.S.rg.t (barePrice D P M m r * ε^2)
      (fourthError (fun t => bareSeed A g μ n m r t (EndPoint.blocks r))
        (leadingFour A g μ n m)) := by
  have h (t) : AtZero A.S.rg.t (baseCap r) (bareSeed A g μ n m r t (EndPoint.blocks r)) :=
    (whole_cost F (Initial.blocks_poly P.odd.pos r) n m (fixedTest D t)).2
  have h₀ := leading_bound F hf hr n
  have hk : 16 * polyPrice D P M m r * ε ≤ 1 := by linarith only [ho.1]
  have hΔ := bare_gap F hf hr n
  exact fourth_jet (zero_le_one.trans A.ref_one) (h 0) (h 1) (h (-1)) (h (1/2)) (h (-(1/2)))
    (hΔ _ (by norm_num)) (hΔ _ (by norm_num)) (hΔ _ (by norm_num)) (hΔ _ (by norm_num))
    h₀ hk (bare_five A g μ n hr) (absorb_weight F hf n m r ho)

end
end ConformalPhi4.Point
