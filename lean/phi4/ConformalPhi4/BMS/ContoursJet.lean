import ConformalPhi4.BMS.Interpolation
import ConformalPhi4.BMS.Stability
import ConformalPhi4.BMS.Extraction
import ConformalPhi4.BMS.Fluctuation

/-! 辅助路径的指数余项。小差用混合方向微分的递推，大差直接用两端的稳定性。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling QEstimate Extract
open private PotentialEstimate.coeff from ConformalPhi4.BMS.Potential
open private Order.eval_le_jet from ConformalPhi4.BMS.TaylorJet
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

variable {n σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
  {h a b c M : ℝ} {φ : Field σ hσ X} {f g p : Field σ hσ X → ℂ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

lemma to_bound (hh : 0 < h) (hf : Jets q φ h n a f) :
    Bound n h φ f (((n:ℝ)+1)*a) :=
  ⟨mul_nonneg (by positivity) hf.nn,hf.smooth,QEstimate.jet_le hh.le hf⟩

lemma from_coeff (hh : 0 < h) (ha : 0 ≤ a) (hf : ContDiff ℝ n f)
    (H : ∀ j ≤ n, PotentialEstimate.coeff q h f φ j ≤ ENNReal.ofReal a) :
    Jets q φ h n a f := by
  refine ⟨ha,hf,fun j hj v hv => ?_⟩
  let u := fun i => h⁻¹ • v i
  have hu (i) : q (u i) ≤ 1 := by
    dsimp only [u]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr hh).le, inv_mul_le_iff₀ hh, mul_one]
    exact hv i
  have he : ENNReal.ofReal (h^j * ‖iteratedFDeriv ℝ j f φ u‖) ≤ ENNReal.ofReal a := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sharp_eval_le _ _ hu) zero_le).trans (H j hj)
  have h' := (ENNReal.ofReal_le_ofReal_iff ha).mp he
  have e : v = fun i => h • u i := funext fun _ => (smul_inv_smul₀ hh.ne' _).symm
  rw [e,ContinuousMultilinearMap.map_smul_univ,prod_const,card_univ,Fintype.card_fin,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  exact h'

lemma from_bound (hh : 0 < h) (hf : Bound n h φ f a) :
    Jets q φ h n ((n.factorial:ℝ)*a) f := by
  refine from_coeff hh (mul_nonneg (by positivity) hf.nn) hf.smooth fun j hj => ?_
  unfold PotentialEstimate.coeff jetCoeff sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have h₁ := (ENNReal.ofReal_le_ofReal_iff hf.nn).mp
    ((Order.eval_le_jet f φ hh hj (fun i => (v i).val) (fun i => (v i).property)).trans hf.jet)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h₁
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (n.factorial:ℝ)]
  exact h₁.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hj) hf.nn)

lemma slot_step (hn : 1 ≤ n) (hf : ContDiff ℝ n f) (he : ‖f φ‖ ≤ a)
    (hp : Jets q φ h n b p) (hg : Jets q φ h n c g)
    (hd : ∀ v, slot f v = fun y => g y * slot p v y) :
    Jets q φ h n (a + 2^n*(c*b)) f := by
  have ha := (norm_nonneg _).trans he
  have hbc := mul_nonneg hg.nn hp.nn
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨by positivity,hf,fun j hj v hv => ?_⟩
    cases j with
    | zero =>
      rw [iteratedFDeriv_zero_apply]
      exact he.trans (le_add_of_nonneg_right (by positivity))
    | succ j =>
      have ht := Stability.mul hg.lower (hp.slot_bound (hv (Fin.last j)))
      have hu := ht.bound j (by omega) (Fin.init v) (fun i => hv i.castSucc)
      rw [← hd,slot_eq hf _ φ (by omega),Fin.snoc_init_self] at hu
      exact hu.trans (le_add_of_nonneg_of_le ha
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ _)) hbc))

def tail1 (p : V → ℂ) (y : V) := Complex.exp (p y) - 1
def tail2 (p : V → ℂ) (y : V) := tail1 p y - p y
def tail3 (p : V → ℂ) (y : V) := tail2 p y - p y ^ 2 / 2

def e0 (n : ℕ) := (n.factorial:ℝ) * Real.exp (1+n*(2:ℝ)^n)
def e1 (n : ℕ) := 2 + 2^n * e0 n
def e2 (n : ℕ) := 1 + 2^n * e1 n
def e3 (n : ℕ) := 1 + 2^n * e2 n

lemma third (hn : 1 ≤ n) (hh : 0 < h) (hp : Jets q φ h n a p) (ha : a ≤ 1) :
    Jets q φ h n (e3 n * a^3) (tail3 p) := by
  have hφ := hp.eval.trans ha
  have he : Bound n h φ (fun y => Complex.exp (p y)) (Real.exp (1+n*(2:ℝ)^n)) :=
    ⟨(Real.exp_pos _).le,hp.smooth.cexp,(Stability.exp_bound hh.le hp).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) ha)))⟩
  have h0 : Jets q φ h n (e0 n) (fun y => Complex.exp (p y)) := from_bound hh he
  have hdiff (y) := (hp.smooth.differentiable (by simp; omega) y).hasFDerivAt
  have h1 : Jets q φ h n (e1 n * a) (tail1 p) := by
    refine (slot_step hn (f := tail1 p) (hp.smooth.cexp.sub contDiff_const)
      ((Complex.norm_exp_sub_one_le hφ).trans (mul_le_mul_of_nonneg_left hp.eval zero_le_two))
      hp h0 ?_).mono (le_of_eq (by unfold e1; ring))
    intro v
    funext y
    unfold slot tail1
    rw [((hdiff y).cexp.sub_const 1).fderiv]
    rfl
  have h2 : Jets q φ h n (e2 n * a^2) (tail2 p) := by
    refine (slot_step hn (f := tail2 p) (h1.smooth.sub hp.smooth)
      ((Complex.norm_exp_sub_one_sub_id_le hφ).trans (pow_le_pow_left₀ (norm_nonneg _) hp.eval 2))
      hp h1 ?_).mono (le_of_eq (by unfold e2; ring))
    intro v
    funext y
    unfold slot tail2 tail1
    erw [(((hdiff y).cexp.sub_const 1).sub (hdiff y)).fderiv]
    change Complex.exp (p y) * fderiv ℝ p y v - fderiv ℝ p y v = _
    ring
  have h3 : ‖tail3 p φ‖ ≤ a^3 := by
    have ht := Complex.exp_bound hφ (by decide : 0 < 3)
    norm_num [sum_range_succ, Nat.factorial] at ht
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hp.eval 3)
    unfold tail3 tail2 tail1
    rw [show Complex.exp (p φ) - 1 - p φ - p φ^2/2 =
      Complex.exp (p φ) - (1 + p φ + p φ^2/2) by ring]
    linarith [show 0 ≤ ‖p φ‖^3 by positivity]
  refine (slot_step hn (f := tail3 p) (h2.smooth.sub ((hp.smooth.pow 2).div_const _))
    h3 hp h2 ?_).mono (le_of_eq (by unfold e3; ring))
  intro v
  funext y
  have hh2 := ((hdiff y).cexp.sub_const 1).sub (hdiff y)
  have hsq := ((hdiff y).mul (hdiff y)).const_smul ((2:ℂ)⁻¹)
  have heq : tail3 p = fun x => tail2 p x - (2 : ℂ)⁻¹ • (p x * p x) := by
    funext x; simp [tail3,sq,div_eq_mul_inv,mul_comm]
  rw [heq]
  unfold slot tail2 tail1
  erw [(hh2.sub hsq).fderiv]
  change Complex.exp (p y) * fderiv ℝ p y v - fderiv ℝ p y v -
    (2:ℂ)⁻¹ * (p y * fderiv ℝ p y v + p y * fderiv ℝ p y v) = _
  ring

def first (n : ℕ) := (n:ℝ)+1
def secondFee (n : ℕ) := first n * (2^n+1)
def thirdFee (n : ℕ) := first n * (8*e3 n + 2*2^n) + 16 + 4*first n + 2*secondFee n
def singleFee (n : ℕ) := first n + secondFee n + thirdFee n

lemma fees (n : ℕ) : 0 < first n ∧ 0 < secondFee n ∧ 0 < thirdFee n := by
  unfold thirdFee secondFee first e3 e2 e1 e0
  exact ⟨by positivity, by positivity, by positivity⟩

lemma singleFee_pos (n : ℕ) : 0 < singleFee n := by
  obtain ⟨h₁,h₂,h₃⟩ := fees n
  unfold singleFee; positivity

lemma scale_bound (hh : 0 < h) (hf : Bound n h φ f a) (z : ℂ) :
    Bound n h φ (fun ψ => z * f ψ) (‖z‖ * a) :=
  (Bound.const φ z).mul hf hh.le

lemma half_square (hp : Jets q φ h n a p) :
    Jets q φ h n (2^n * a^2) (fun ψ => p ψ ^ 2 / 2) := by
  simp_rw [div_eq_inv_mul]
  have hz : ‖(2:ℂ)⁻¹‖ ≤ 1 := by norm_num
  exact (Stability.times (Stability.pow_two hp) hz).mono (one_mul _).le

variable {u : Field σ hσ X → ℂ}

lemma small_tail (hn : 1 ≤ n) (hh : 0 < h) (hp : Jets q φ h n a p)
    (hu : Jets q φ h n (a^2) u) (ha : 2*a ≤ 1) :
    Jets q φ h n ((8*e3 n + 2*2^n)*a^3)
      (fun ψ => Complex.exp (p ψ + u ψ) - 1 - p ψ - (p ψ ^ 2 / 2 + u ψ)) := by
  have h0 := hp.nn
  have h1 : a ≤ 1 := by linarith
  have h2 : a^2 ≤ a := by rw [sq]; exact mul_le_of_le_one_right h0 h1
  have h₃ := third hn hh ((hp.add hu).mono (by linarith : a+a^2 ≤ 2*a)) ha
  have huv := Stability.mul hp hu
  have hq := (half_square hu).mono (mul_le_mul_of_nonneg_left
    (show (a^2)^2 ≤ a^3 by
      rw [← pow_mul,show 2*2 = 3+1 by rfl,pow_succ]
      exact mul_le_of_le_one_right (by positivity) h1) (by positivity))
  have eq : (fun ψ => Complex.exp (p ψ + u ψ) - 1 - p ψ - (p ψ ^ 2 / 2 + u ψ)) =
      fun ψ => tail3 (fun x => p x + u x) ψ + p ψ * u ψ + u ψ ^ 2 / 2 := by
    funext ψ; unfold tail3 tail2 tail1; ring
  rw [eq]
  exact ((h₃.add huv).add hq).mono (le_of_eq (by ring))

lemma cubic_tail (hn : 1 ≤ n) (hh : 0 < h) (hp : Jets q φ h n a p)
    (hu : Jets q φ h n (a^2) u) (hf : Bound n h φ f M) (hg : Bound n h φ g M)
    (he : ∀ x, g x = f x * Complex.exp (p x + u x)) :
    let s := fun x => f x * p x
    let t := fun x => f x * (p x ^ 2 / 2 + u x)
    Bound n h φ s (M * (first n*a)) ∧ Bound n h φ t (M * (secondFee n*a^2)) ∧
    Bound n h φ (fun x => g x - f x - s x - t x) (M * (thirdFee n*a^3)) := by
  intro s t
  have hs := hf.mul (to_bound hh hp) hh.le
  have ht : Bound n h φ t (M * (secondFee n*a^2)) :=
    (hf.mul (to_bound hh ((half_square hp).add hu)) hh.le).mono
      (le_of_eq (by unfold secondFee first; ring))
  refine ⟨hs,ht,?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := fees n
  have hM := hf.nn
  have h0 := hp.nn
  by_cases ha : 2*a ≤ 1
  · have eq : (fun x => g x - f x - s x - t x) =
        fun x => f x * (Complex.exp (p x + u x) - 1 - p x - (p x ^ 2 / 2 + u x)) := by
      funext x; rw [he]; unfold s t; ring
    rw [eq]
    refine (hf.mul (to_bound hh (small_tail hn hh hp hu ha)) hh.le).mono
      (mul_le_mul_of_nonneg_left ?_ hM)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold thirdFee first at *; linarith) (by positivity)
  refine (((hg.sub hf).sub hs).sub ht).mono ?_
  have h2 : a ≤ 2*a^2 := by nlinarith
  have h4 : a^2 ≤ 2*a^3 := by nlinarith [mul_le_mul_of_nonneg_right h2 h0]
  have h8 : 1 ≤ 8*a^3 := by linarith
  have hz : 0 ≤ first n * (8*e3 n + 2*2^n) := by unfold e3 e2 e1 e0; positivity
  change M + M + M * (first n * a) + M * (secondFee n * a^2) ≤ _
  unfold thirdFee
  linarith only [mul_le_mul_of_nonneg_left h8 hM,
    mul_le_mul_of_nonneg_left (show a ≤ 4*a^3 by linarith) (mul_nonneg hM h₁.le),
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hM h₂.le),
    mul_nonneg hM (mul_nonneg hz (pow_nonneg h0 3))]

def powers (r : ℝ) := r + r^2 + r^3
lemma powers_pos {r : ℝ} (hr : 0 < r) : 0 < powers r := by unfold powers; positivity

theorem single_estimate (hn : 1 ≤ n) (hh : 0 < h) (hp : Jets q φ h n a p)
    (hu : Jets q φ h n (a^2) u) (hf : Bound n h φ f M) (hg : Bound n h φ g M)
    (he : ∀ x, g x = f x * Complex.exp (p x + u x)) {z : ℂ} {r W : ℝ}
    (hr : 0 < r) (hw : 1 ≤ W) (hz : ‖z‖ * a ≤ r * W) :
    let s := fun x => f x * p x
    let t := fun x => f x * (p x ^ 2 / 2 + u x)
    Bound n h φ (fun x => z*s x + z^2*t x + z^3*(g x - f x - s x - t x))
      (M * singleFee n * powers r * W^3) := by
  intro s t
  obtain ⟨hs,ht,hb⟩ := cubic_tail hn hh hp hu hf hg he
  refine (((scale_bound hh hs z).add (scale_bound hh ht (z^2))).add
    (scale_bound hh hb (z^3))).mono ?_
  rw [norm_pow,norm_pow]
  have h0 := hp.nn
  have hM := hf.nn
  obtain ⟨h₁,h₂,h₃⟩ := fees n
  have h₀ := zero_lt_one.trans_le hw
  have hpw (j : ℕ) (hj : j ≤ 3) :
      (‖z‖ * a)^j ≤ r^j * W^3 := by
    refine (pow_le_pow_left₀ (by positivity) hz _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hj) (by positivity)
  calc
    _ = M * first n * (‖z‖*a)^1 + M * secondFee n * (‖z‖*a)^2 +
        M * thirdFee n * (‖z‖*a)^3 := by ring
    _ ≤ M * singleFee n * (r^1 * W^3) + M * singleFee n * (r^2 * W^3) +
        M * singleFee n * (r^3 * W^3) := by
      have := singleFee_pos n
      gcongr <;> first | exact hpw _ (by decide) | unfold singleFee; linarith
    _ = _ := by unfold powers; ring

end
end ConformalPhi4.BMS.Order.Interpolation
