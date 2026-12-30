import ConformalPhi4.BMS.Potential
import ConformalPhi4.BMS.CubeSobolev

/-! 附录 A，B4。在势差的射流小于一时，把指数差分解成一个端点指数和
势差的指数减一。其余情形直接相加两端的稳定性界。两种情形都只需较小的
四次积分提供衰减，因而不要求两个背景场的大小相近。 -/

open MeasureTheory Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

open private PotentialEstimate.coeff PotentialEstimate.exp_succ
  PotentialEstimate.quad PotentialEstimate.vacuum PotentialEstimate.W
  PotentialEstimate.W_smooth PotentialEstimate.coefficients
  PotentialEstimate.piece PotentialEstimate.minus_potential PotentialEstimate.piece_formula
  PotentialEstimate.quartic_nonneg PotentialEstimate.scale PotentialEstimate.scale_one
  PotentialEstimate.stable_radius from ConformalPhi4.BMS.Potential
set_option autoImplicit false

namespace PEstimate

section Exponent

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
local notation "P₀" => directionNorm σ hσ X
variable {n : ℕ} {f g : Field σ hσ X → ℂ} {φ : Field σ hσ X} {h a M : ℝ}

private lemma jet_mul (hh : 0 ≤ h) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (φ : V) :
    Order.fieldJet n h (fun ψ => f ψ * g ψ) φ ≤
      Order.fieldJet n h f φ * Order.fieldJet n h g φ := by
  let u := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff P₀ f φ i
  let v := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff P₀ g φ i
  refine le_trans (b := ∑ j ∈ range (n+1), ∑ i ∈ range (j+1), u i * v (j-i)) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (mul_le_mul_of_nonneg_left (jetCoeff_mul_le (n := j) P₀ (hf.of_le (by exact_mod_cast hj'))
      (hg.of_le (by exact_mod_cast hj')) φ) zero_le).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,jetCost_mul (Nat.le_of_lt_succ (mem_range.mp hi)) hh]
    exact mul_mul_mul_comm _ _ _ _
  · rw [sum_range_diag_flip (n+1) (fun i j => u i * v j)]
    unfold Order.fieldJet
    rw [sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))

private lemma jet_sub (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (h : ℝ) (φ : V) :
    Order.fieldJet n h (fun ψ => f ψ - g ψ) φ ≤
      Order.fieldJet n h f φ + Order.fieldJet n h g φ := by
  unfold Order.fieldJet
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← mul_add,fun_iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hj')).contDiffAt
    (hg.of_le (by exact_mod_cast hj')).contDiffAt]
  refine mul_le_mul_of_nonneg_left (iSup_le fun v => ?_) zero_le
  rw [sub_apply]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (sharp_eval_le _ _ (fun i => (v i).property))
    (sharp_eval_le _ _ (fun i => (v i).property))

private def rate (n : ℕ) := Real.exp 1 * (1 + 2^n)^n * 2^n
private def price (n : ℕ) := (n+1:ℝ) * rate n + 2

private lemma rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity
private lemma price_two (n : ℕ) : 2 ≤ price n :=
  le_add_of_nonneg_left (mul_nonneg (by positivity) (rate_pos n).le)

private lemma jet_expm1 (hh : 0 ≤ h) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hf : ContDiff ℝ n f) (hb : ∀ j ≤ n, PotentialEstimate.coeff P₀ h f φ j ≤ ENNReal.ofReal a) :
    Order.fieldJet n h (fun ψ => Complex.exp (f ψ) - 1) φ ≤
      ENNReal.ofReal (price n * a) := by
  have h0 : ‖f φ‖ ≤ a := by
    have hc := hb 0 (Nat.zero_le _)
    rw [PotentialEstimate.coeff,pow_zero,ENNReal.ofReal_one,one_mul] at hc
    have hz := (sharp_eval_le (p := P₀) (iteratedFDeriv ℝ 0 f φ) (fun _ => 0)
      (fun i => Fin.elim0 i)).trans hc
    rw [iteratedFDeriv_zero_apply] at hz
    exact (ENNReal.ofReal_le_ofReal_iff ha).mp hz
  have hr := (Complex.re_le_norm _).trans (h0.trans ha')
  let u := fun ψ => Complex.exp (f ψ)
  have step {j : ℕ} (hj : j+1 ≤ n) :=
    PotentialEstimate.exp_succ hh hf (fun k _ hk => hb k hk) hj
  have es (k : ℕ) (hk : k ≤ n) : (∑ i ∈ range (k+1), PotentialEstimate.coeff P₀ h u φ i) ≤
      ENNReal.ofReal (Real.exp 1 * (1 + 2^n)^k) := by
    induction k with
    | zero =>
      simp only [zero_add,sum_range_one,PotentialEstimate.coeff,pow_zero,ENNReal.ofReal_one,one_mul,mul_one]
      refine iSup_le fun v => ?_
      rw [iteratedFDeriv_zero_apply,Complex.norm_exp]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hr)
    | succ k ih =>
      rw [sum_range_succ]
      refine (add_le_add le_rfl (step hk)).trans ?_
      rw [← mul_one_add,pow_succ,← mul_assoc,ENNReal.ofReal_mul
        (by positivity : 0 ≤ Real.exp 1 * (1 + 2^n)^k)]
      refine mul_le_mul (ih (by omega)) ?_ zero_le zero_le
      rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ha'))
  have hterm (j : ℕ) (hj : j ≤ n) :
      PotentialEstimate.coeff P₀ h (fun ψ => Complex.exp (f ψ) - 1) φ j ≤ ENNReal.ofReal (rate n * a) := by
    cases j with
    | zero =>
      rw [PotentialEstimate.coeff,pow_zero,ENNReal.ofReal_one,one_mul]
      refine iSup_le fun v => ?_
      rw [iteratedFDeriv_zero_apply]
      have he := cexp_sub_le hr (show (0:ℂ).re ≤ 1 by simp)
      rw [Complex.exp_zero,sub_zero] at he
      refine ENNReal.ofReal_le_ofReal (he.trans (mul_le_mul ?_ h0 (norm_nonneg _) (rate_pos n).le))
      exact (le_mul_of_one_le_right (Real.exp_pos _).le
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity) : (1:ℝ) ≤ 1+2^n) (n := n))).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
    | succ j =>
      have hu : ContDiff ℝ (j+1:ℕ) u := hf.cexp.of_le (by exact_mod_cast hj)
      unfold PotentialEstimate.coeff jetCoeff
      rw [fun_iteratedFDeriv_sub_apply hu.contDiffAt contDiffAt_const,
        iteratedFDeriv_succ_const,Pi.zero_apply,sub_zero]
      refine (step hj).trans ?_
      rw [rate,mul_assoc _ ((2:ℝ)^n),ENNReal.ofReal_mul
        (by positivity : 0 ≤ Real.exp 1 * (1 + 2^n)^n)]
      refine mul_le_mul_of_nonneg_right ((es j (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)) zero_le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)) (Real.exp_pos _).le
  refine le_trans (b := ∑ _j ∈ range (n+1), ENNReal.ofReal (rate n*a)) ?_ ?_
  · refine sum_le_sum fun j hj => le_trans ?_ (hterm j (Nat.le_of_lt_succ (mem_range.mp hj)))
    have hfac : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (div_le_self (pow_nonneg hh _) hfac))
      zero_le
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (rate_pos n).le ha),
      sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) ha)

private lemma jet_exp_diff (hh : 0 ≤ h) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hF : Order.fieldJet n h (fun ψ => Complex.exp (f ψ)) φ ≤ ENNReal.ofReal M)
    (hG : Order.fieldJet n h (fun ψ => Complex.exp (g ψ)) φ ≤ ENNReal.ofReal M)
    (hb : ∀ j ≤ n, PotentialEstimate.coeff P₀ h (fun ψ => f ψ - g ψ) φ j ≤ ENNReal.ofReal a) :
    Order.fieldJet n h (fun ψ => Complex.exp (f ψ) - Complex.exp (g ψ)) φ ≤
      ENNReal.ofReal (M * (price n * a)) := by
  rcases le_total a 1 with ha'|ha'
  · have he : (fun ψ => Complex.exp (f ψ) - Complex.exp (g ψ)) =
        fun ψ => Complex.exp (g ψ) * (Complex.exp (f ψ - g ψ) - 1) := by
      funext ψ
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one]
    rw [he,ENNReal.ofReal_mul hM]
    exact (jet_mul hh hg.cexp ((hf.sub hg).cexp.sub contDiff_const) φ).trans
      (mul_le_mul hG (jet_expm1 hh ha ha' (hf.sub hg) hb) zero_le zero_le)
  · refine (jet_sub hf.cexp hg.cexp h φ).trans ((add_le_add hF hG).trans ?_)
    rw [← ENNReal.ofReal_add hM hM,← mul_two]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((price_two n).trans
      (le_mul_of_one_le_right (zero_le_two.trans (price_two n)) ha')) hM)

end Exponent

local notation "W₀" => PotentialEstimate.W
local notation "Q₀" => PotentialEstimate.quad
local notation "V₀" => PotentialEstimate.vacuum

section Scalar

variable {B d h R Z u v s t b b' : ℝ} {g m : ℂ}

private lemma low (hh : 0 ≤ h) (hR : 1 ≤ R) (hhR : h ≤ R) (hu : |u| ≤ R)
    (a : ℂ) {k : ℕ} (hk : k ≤ 2) (j : ℕ) :
    h^j * ‖iteratedDeriv j (fun x : ℝ => x^k • a) u‖ ≤ 4 * R^2 * ‖a‖ := by
  have hR' := zero_le_one.trans hR
  rw [iteratedDeriv_smul_const (contDiffAt_id.pow k),iteratedDeriv_pow,norm_smul,
    Real.norm_eq_abs,abs_mul,abs_pow,Nat.abs_cast]
  rcases le_or_gt j k with hj|hj
  · have hdesc : (k.descFactorial j : ℝ) ≤ 4 := by
      have he : k.descFactorial j ≤ 2^2 := (Nat.descFactorial_le_pow k _).trans
        ((Nat.pow_le_pow_left hk j).trans (Nat.pow_le_pow_right (by decide) (hj.trans hk)))
      exact_mod_cast he
    calc
      _ ≤ R^j * (4 * R^(k-j) * ‖a‖) := by gcongr
      _ = 4 * R^k * ‖a‖ := by
        rw [show R^k = R^j * R^(k-j) by rw [← pow_add,Nat.add_sub_of_le hj]]
        ring
      _ ≤ _ := by gcongr
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj,Nat.cast_zero,zero_mul,zero_mul,mul_zero]
    positivity

private lemma high (hh : 0 ≤ h) (hR : 1 ≤ R) (hhR : h ≤ R) (hZ : 1 ≤ Z)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (huv : |u-v| ≤ Z) (a : ℂ) (j : ℕ) :
    h^j * ‖iteratedDeriv j (fun x : ℝ => x^4 • a) u -
      iteratedDeriv j (fun x : ℝ => x^4 • a) v‖ ≤ 1024 * Z * R^3 * ‖a‖ := by
  have hR' := zero_le_one.trans hR
  have hZ' := zero_le_one.trans hZ
  rw [iteratedDeriv_smul_const (contDiffAt_id.pow 4),iteratedDeriv_smul_const (contDiffAt_id.pow 4),
    iteratedDeriv_pow,iteratedDeriv_pow,← sub_smul,← mul_sub,norm_smul,Real.norm_eq_abs,
    abs_mul,Nat.abs_cast]
  rcases lt_or_ge j 4 with hj|hj
  · have hdesc : ((4:ℕ).descFactorial j : ℝ) ≤ 256 := by
      have he : (4:ℕ).descFactorial j ≤ 4^4 := (Nat.descFactorial_le_pow 4 j).trans
        (Nat.pow_le_pow_right (by decide) hj.le)
      exact_mod_cast he
    have hp : |u^(4-j)-v^(4-j)| ≤ Z*4*R^(4-j-1) := by
      refine (abs_pow_sub_pow_le u v (4-j)).trans ?_
      have he : ((4-j:ℕ):ℝ) ≤ 4 := by exact_mod_cast Nat.sub_le 4 j
      have hr := max_le hu hv
      gcongr
    calc
      _ ≤ R^j * (256 * (Z*4*R^(4-j-1)) * ‖a‖) := by gcongr
      _ = _ := by
        rw [show R^3 = R^j * R^(4-j-1) by rw [← pow_add,show j+(4-j-1) = 3 by omega]]
        ring
  · rw [Nat.sub_eq_zero_of_le hj,pow_zero,pow_zero,sub_self,abs_zero,mul_zero,zero_mul,mul_zero]
    positivity

private lemma expansion (g m : ℂ) (b t : ℝ) (j : ℕ) :
    iteratedDeriv j (W₀ g m b) t =
      iteratedDeriv j (fun x : ℝ => x^4 • (-g)) t +
      (iteratedDeriv j (fun x : ℝ => x^2 • Q₀ g m b) t +
       iteratedDeriv j (fun x : ℝ => x^0 • V₀ g m b) t) := by
  have hc (k : ℕ) (a : ℂ) : ContDiffAt ℝ j (fun x : ℝ => x^k • a) t :=
    (contDiffAt_id.pow _).smul contDiffAt_const
  rw [← iteratedDeriv_fun_add (hc 2 _) (hc 0 _),
      ← iteratedDeriv_fun_add (hc 4 _) ((hc 2 _).add (hc 0 _))]
  congr 2
  funext x
  simp only [PotentialEstimate.W,pow_zero,one_smul]
  abel

/-- 四次项的最高次系数相消，包括 `j = 0`。 -/
private lemma cubic (hB : 1 ≤ B) (hd : 0 ≤ d) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (hb : |b| ≤ B) (hb' : |b'| ≤ B) (hh : 0 ≤ h) (hR : 1 ≤ R) (hhR : h ≤ R)
    (hZ : 1 ≤ Z) (hu : |u| ≤ R) (hv : |v| ≤ R) (huv : |u-v| ≤ Z) (j : ℕ) :
    h^j * ‖iteratedDeriv j (W₀ g m b) u - iteratedDeriv j (W₀ g m b') v‖ ≤
      4000 * B^2 * d * Z * R^3 := by
  have hR' := zero_le_one.trans hR
  have hZ' := zero_le_one.trans hZ
  have hlow (x c : ℝ) (hx : |x| ≤ R) (hc : |c| ≤ B) :
      h^j * ‖iteratedDeriv j (fun y : ℝ => y^2 • Q₀ g m c) x +
        iteratedDeriv j (fun y : ℝ => y^0 • V₀ g m c) x‖ ≤ 160 * B^2*d*Z*R^3 := by
    obtain ⟨h₂,h₀⟩ := PotentialEstimate.coefficients hB hd hg hm hc
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hh _)).trans ?_
    rw [mul_add]
    refine (add_le_add (low hh hR hhR hx _ (by decide) j)
      (low hh hR hhR hx _ (by decide) j)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left h₀ (by positivity))).trans ?_
    have h₂₃ := (pow_le_pow_right₀ hR (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) hZ)
    linarith only [mul_le_mul_of_nonneg_left h₂₃ (by positivity : 0 ≤ B^2*d)]
  rw [expansion,expansion,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hh _)).trans ?_
  rw [mul_add]
  refine (add_le_add (high hh hR hhR hZ hu hv huv _ j)
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hh _))).trans ?_
  rw [mul_add (h^j),norm_neg]
  refine (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
    (add_le_add (hlow u b hu hb) (hlow v b' hv hb'))).trans ?_
  have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ hB (n := 2))
    (by positivity : 0 ≤ d*Z*R^3)
  linarith only [ht,show 0 ≤ d*Z*R^3 by positivity]

private def poly (B : ℝ) : ℝ := 32000 * B^2

/-- `s` 在联合范数下取 `d^(1/4)`，在零背景下取 `1`。
`t` 可任选两个场值之一。 -/
private lemma scalar_gap (hB : 1 ≤ B) (hd : 0 ≤ d) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (hb : |b| ≤ B) (hb' : |b'| ≤ B) (hh : 0 ≤ h) (hZ : 1 ≤ Z)
    (hs : 0 < s) (hs' : s ≤ 1) (hsh : s*h ≤ Z)
    (huv : |u-v| ≤ Z) (ht : max |u| |v| ≤ |t|+Z) (j : ℕ) :
    h^j * ‖iteratedDeriv j (W₀ g m b) u - iteratedDeriv j (W₀ g m b') v‖ ≤
      poly B * (d / s^3) * Z^5 * (1 + s^4 * t^4) := by
  let R := max (max 1 h) (max |u| |v|)
  have hR : 1 ≤ R := (le_max_left ..).trans (le_max_left ..)
  have hhR : h ≤ R := (le_max_right ..).trans (le_max_left ..)
  have hu : |u| ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hv : |v| ≤ R := (le_max_right ..).trans (le_max_right ..)
  have hZ' := zero_le_one.trans hZ
  let L := max Z (s * |t|)
  have hL : Z ≤ L := le_max_left ..
  have hL' : s * |t| ≤ L := le_max_right ..
  have hL₁ := hZ.trans hL
  have hR₁ : s * R ≤ 2 * L := by
    unfold R
    rw [mul_max_of_nonneg _ _ hs.le,mul_max_of_nonneg _ _ hs.le,mul_one]
    refine max_le (max_le (by linarith) (by linarith)) ?_
    linarith only [mul_le_mul_of_nonneg_left ht hs.le,
      mul_le_of_le_one_left hZ' hs',hL,hL']
  have h₄ : L^4 ≤ Z^4 * (1+s^4*t^4) := by
    unfold L
    rcases le_total Z (s * |t|) with he|he
    · rw [max_eq_right he,mul_pow,show |t|^4 = t^4 by
        rw [show 4 = 2*2 by decide,pow_mul,pow_mul,sq_abs]]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hZ))
    · rw [max_eq_left he]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have h₃ : (s*R)^3 ≤ 8 * (Z^4 * (1+s^4*t^4)) := by
    refine (pow_le_pow_left₀ (by have := zero_le_one.trans hR; positivity) hR₁ 3).trans ?_
    rw [mul_pow,show (2:ℝ)^3 = 8 by norm_num]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL₁ (by decide : 3 ≤ 4)).trans h₄)
      (by norm_num)
  refine (cubic hB hd hg hm hb hb' hh hR hhR hZ hu hv huv j).trans ?_
  calc
    _ = 4000 * B^2 * (d/s^3) * Z * (s*R)^3 := by field_simp
    _ ≤ 4000 * B^2 * (d/s^3) * Z * (8 * (Z^4 * (1+s^4*t^4))) := by gcongr
    _ = _ := by unfold poly; ring

end Scalar

section Difference

variable {σ : ℕ} {hσ : 2 ≤ σ} {l : Blk}
local notation "V" => Field σ hσ (Singleton.singleton l)
local notation "P₀" => directionNorm σ hσ (Singleton.singleton l)
variable {B d h s b b' Z : ℝ} {g m : ℂ}

private def action (g m : ℂ) (b : ℝ) (φ : V) := -potential Set.univ g m b φ
private def fourth (φ : V) := quarticOn Set.univ φ

private lemma fourth_nn (φ : V) : 0 ≤ fourth φ := PotentialEstimate.quartic_nonneg _ _

private lemma fourth_eq (φ : V) : fourth φ = ∫ y in cb l, blockValue φ y ^ 4 := by
  rw [fourth,quarticOn,sum_eq_single_of_mem ⟨l,mem_singleton_self l⟩ (mem_univ _)]
  · rw [Set.univ_inter]; rfl
  · exact fun z _ hn => False.elim (hn (Subtype.ext (mem_singleton.mp z.property)))

private lemma value_cont (φ : V) : ContinuousOn (blockValue φ) (cube l.pos) :=
  ((fieldHasTraces φ).1 ⟨l,mem_singleton_self l⟩ (zeroIndex 2)).1

private lemma fourth_zero : fourth (0 : V) = 0 := by
  rw [fourth_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
  have h0 : |blockValue (0 : V) y| ≤ P₀ 0 :=
    trace_le_direction _ _ _ (cb_sub_cube hy)
  rw [map_zero,abs_nonpos_iff] at h0
  rw [h0]; norm_num

private def density (g m : ℂ) (b : ℝ) (φ : V) {j : ℕ} (v : Fin j → V) (y : E3) :=
  (∏ i, blockValue (v i) y) • iteratedDeriv j (W₀ g m b) (blockValue φ y)

private lemma density_int (g m : ℂ) (b : ℝ) (φ : V) {j : ℕ} (v : Fin j → V) :
    IntegrableOn (density g m b φ v) (cb l) := by
  have hp : ContinuousOn (fun y => ∏ i, blockValue (v i) y) (cube l.pos) :=
    continuousOn_finsetProd _ fun i _ => value_cont (v i)
  have hw := (PotentialEstimate.W_smooth g m b j).continuous_iteratedDeriv' j
  exact ((hp.smul (hw.comp_continuousOn (value_cont φ))).integrableOn_compact
    (cube_compact _)).mono_set cb_sub_cube

private lemma action_formula (T : TraceBound σ hσ {l}) (g m : ℂ) (b : ℝ) (j : ℕ) :
    ContDiff ℝ j (action (hσ := hσ) (l := l) g m b) ∧
    ∀ (φ : V) (v : Fin j → V), iteratedFDeriv ℝ j (action g m b) φ v =
      ∫ y in cb l, density g m b φ v y := by
  let x : ({l} : Finset Blk) := ⟨l,mem_singleton_self l⟩
  have he : action (hσ := hσ) (l := l) g m b =
      PotentialEstimate.piece (hσ := hσ) Set.univ g m b x := by
    unfold action
    rw [PotentialEstimate.minus_potential]
    funext φ
    exact sum_eq_single_of_mem x (mem_univ _)
      (fun z _ hn => False.elim (hn (Subtype.ext (mem_singleton.mp z.property))))
  rw [he]
  have hh := PotentialEstimate.piece_formula T MeasurableSet.univ g m b x j
  simp only [Set.univ_inter] at hh
  exact hh

private lemma gap_formula (T : TraceBound σ hσ {l}) (g m : ℂ) (b b' : ℝ)
    (ζ φ : V) {j : ℕ} (v : Fin j → V) :
    iteratedFDeriv ℝ j (fun ψ => action g m b (ζ+ψ) - action g m b' ψ) φ v =
      ∫ y in cb l, density g m b (ζ+φ) v y - density g m b' φ v y := by
  have hf := action_formula T g m b j
  have hg := action_formula T g m b' j
  have hs : ContDiff ℝ j (fun ψ => action g m b (ζ+ψ)) :=
    hf.1.comp (contDiff_const.add contDiff_id)
  rw [fun_iteratedFDeriv_sub_apply hs.contDiffAt hg.1.contDiffAt,sub_apply,
    iteratedFDeriv_comp_add_left,hf.2,hg.2,integral_sub (density_int ..) (density_int ..)]

private lemma gap_bound (T : TraceBound σ hσ {l}) (hB : 1 ≤ B)
    (hd : 0 ≤ d) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hh : 0 ≤ h) (hZ : 1 ≤ Z) (hs : 0 < s) (hs' : s ≤ 1) (hsh : s*h ≤ Z)
    (ζ φ ξ : V) (hz : P₀ ζ ≤ Z) (hx : ξ = ζ+φ ∨ ξ = φ) (j : ℕ) :
    PotentialEstimate.coeff P₀ h (fun ψ => action g m b (ζ+ψ) - action g m b' ψ) φ j ≤
      ENNReal.ofReal (poly B * (d/s^3) * Z^5 * (1 + s^4 * fourth ξ)) := by
  let A := poly B * (d/s^3) * Z^5
  have h₄ : IntegrableOn (fun y => blockValue ξ y ^ 4) (cb l) :=
    (((value_cont ξ).pow 4).integrableOn_compact (cube_compact _)).mono_set cb_sub_cube
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (cb l) := integrableOn_const (by simp [cb_vol])
  have he : A * (1 + s^4 * fourth ξ) = ∫ y in cb l, A * (1 + s^4 * blockValue ξ y ^ 4) := by
    rw [integral_const_mul,integral_add h₁ (h₄.const_mul (s^4)),integral_const_mul,
      setIntegral_const,Measure.real,cb_vol,ENNReal.toReal_one,one_smul,fourth_eq]
  unfold PotentialEstimate.coeff jetCoeff sharp
  rw [ENNReal.mul_iSup,he]
  refine iSup_le fun v => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hh _),gap_formula T,
    ← Real.norm_of_nonneg (pow_nonneg hh j),← norm_smul,← integral_smul]
  refine ENNReal.ofReal_le_ofReal
    (norm_integral_le_of_norm_le ((h₁.add (h₄.const_mul (s^4))).const_mul A) ?_)
  filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
  have hs₁ : |blockValue (ζ+φ) y - blockValue φ y| ≤ Z := by
    unfold blockValue
    rw [trace_sum _ _ _ _ (cb_sub_cube hy),add_sub_cancel_right]
    exact (trace_le_direction _ _ _ (cb_sub_cube hy)).trans hz
  have hs₂ : max |blockValue (ζ+φ) y| |blockValue φ y| ≤ |blockValue ξ y| + Z := by
    have h₀ := (abs_sub_abs_le_abs_sub _ _).trans hs₁
    rw [abs_sub_comm] at hs₁
    have h₁' := (abs_sub_abs_le_abs_sub _ _).trans hs₁
    rcases hx with rfl|rfl <;> exact max_le (by linarith) (by linarith)
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hh j),density,density,← smul_sub,norm_smul]
  refine le_trans ?_ (scalar_gap hB hd hg hm hb hb' hh hZ hs hs' hsh hs₁ hs₂ j)
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (pow_nonneg hh _)
  rw [Real.norm_eq_abs,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
    (trace_le_direction _ _ _ (cb_sub_cube hy)).trans (v i).property

private lemma stable (n : ℕ) (T : TraceBound σ hσ {l}) (hB : 1 ≤ B)
    (hd : 0 < d) (hd' : d ≤ (PotentialEstimate.scale n B)⁻¹ ^ 4) (hr : d / 2 ≤ g.re)
    (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B)
    (hh : 0 < h) (hh' : d*h^4 ≤ (PotentialEstimate.scale n B)⁻¹ ^ 4)
    (φ : V) {q : ℝ} (hq : q ≤ d * fourth φ) :
    Order.fieldJet n h (fun ψ => Complex.exp (action g m b ψ)) φ ≤
      ENNReal.ofReal (2 * Real.exp (-(q/4))) := by
  refine (PotentialEstimate.stable_radius n hB T MeasurableSet.univ hd hd' hr hg hm hb hh hh' φ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hc : positiveBlocks {l} Set.univ ≤ 1 :=
    (card_filter_le ..).trans_eq (card_singleton l)
  refine mul_le_mul ((pow_le_pow_right₀ one_le_two hc).trans_eq (pow_one _)) ?_
    (Real.exp_pos _).le zero_le_two
  apply Real.exp_le_exp.mpr
  unfold fourth at hq
  linarith

private lemma decay (q : ℝ) : Real.exp (-(q/4)) * (1+q) ≤ 4 := by
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (q/4)]

private lemma pointwise (n : ℕ) (T : TraceBound σ hσ {l}) (hB : 1 ≤ B)
    (hd : 0 < d) (hd' : d ≤ (PotentialEstimate.scale n B)⁻¹ ^ 4) (hr : d / 2 ≤ g.re)
    (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hh : 0 < h) (hh' : d*h^4 ≤ (PotentialEstimate.scale n B)⁻¹ ^ 4)
    (hZ : 1 ≤ Z) (hs : 0 < s) (hs' : s ≤ 1) (hsh : s*h ≤ Z)
    (ζ φ : V) (hz : P₀ ζ ≤ Z) (he : s^4 = d ∨ φ = 0) :
    Order.fieldJet n h (localP g m b b' ζ) φ ≤
      ENNReal.ofReal (8 * price n * poly B * (d/s^3) * Z^5) := by
  obtain ⟨ξ,hx,h₁,h₂⟩ : ∃ ξ : V, (ξ = ζ+φ ∨ ξ = φ) ∧
      s^4 * fourth ξ ≤ d * fourth (ζ+φ) ∧ s^4 * fourth ξ ≤ d * fourth φ := by
    rcases he with he|he
    · rw [he]
      rcases le_total (d * fourth (ζ+φ)) (d * fourth φ) with hl|hl
      · exact ⟨_,Or.inl rfl,le_rfl,hl⟩
      · exact ⟨_,Or.inr rfl,hl,le_rfl⟩
    · refine ⟨φ,Or.inr rfl,?_,?_⟩ <;> rw [he,fourth_zero,mul_zero]
      · exact mul_nonneg hd.le (fourth_nn _)
      · rw [mul_zero]
  let q := s^4 * fourth ξ
  have hq : 0 ≤ q := mul_nonneg (by positivity) (fourth_nn _)
  have hp := zero_lt_two.trans_le (price_two n)
  have hZ' := zero_lt_one.trans_le hZ
  have hf : ContDiff ℝ n (fun ψ => action g m b (ζ+ψ)) :=
    (action_formula T g m b n).1.comp (contDiff_const.add contDiff_id)
  have hF : Order.fieldJet n h (fun ψ => Complex.exp (action g m b (ζ+ψ))) φ ≤
      ENNReal.ofReal (2 * Real.exp (-(q/4))) := by
    let f := fun ψ : V => Complex.exp (action g m b ψ)
    change Order.fieldJet n h (fun ψ => f (ζ+ψ)) φ ≤ _
    unfold Order.fieldJet
    simp only [iteratedFDeriv_comp_add_left]
    exact stable n T hB hd hd' hr hg hm hb hh hh' _ h₁
  have hG := stable n T hB hd hd' hr hg hm hb' hh hh' _ h₂
  have ha : 0 ≤ poly B * (d/s^3) * Z^5 * (1 + q) := by unfold poly; positivity
  refine (jet_exp_diff hh.le ha (by positivity) hf (action_formula T g m b' n).1 hF hG
    (fun j _ => gap_bound T hB hd.le hg hm hb hb' hh.le hZ hs hs' hsh ζ φ ξ hz hx j)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hp' : 0 ≤ poly B := by unfold poly; positivity
  linarith only [mul_le_mul_of_nonneg_left (decay q)
    (show 0 ≤ price n * poly B * (d/s^3) * Z^5 by positivity)]

end Difference

section Regulators
open CubeSobolev

/-- 对涨落只需一次固定五次幂的估计，常数可按 `α₀` 统一选取。 -/
private lemma polynomial_regulator (σ : ℕ) (hs : 4 ≤ σ) {κ α₀ H : ℝ}
    (hκ : 0 < κ) (hα : 0 < α₀) (hH : 1 ≤ H) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : Finset Blk} {α : ℝ}, α₀ ≤ α →
      ∀ ζ : Field σ ((by decide : 2 ≤ 4).trans hs) X,
        (H + directionNorm σ ((by decide : 2 ≤ 4).trans hs) X ζ)^5 ≤ D * fluctReg κ α ζ := by
  obtain ⟨C,hC,ht⟩ := cube_sobolev σ hs
  let η := min κ α₀
  have hη : 0 < η := lt_min hκ hα
  have hH' := zero_lt_one.trans_le hH
  let L := H + 1 + C/η
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L^5 * (Nat.factorial 5 : ℝ) * Real.exp 1,by positivity,?_⟩
  intro X α ha ζ
  let r := κ * gradientEnergy ζ + α * massEnergy ζ
  have hg := gradient_nn ζ
  have hm := mass_nn ζ
  have ha' := hα.trans_le ha
  have hr : 0 ≤ r := by unfold r; positivity
  have he : η * (massEnergy ζ + gradientEnergy ζ) ≤ r := by
    rw [mul_add,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) hg)
      (mul_le_mul_of_nonneg_right ((min_le_right ..).trans ha) hm)
  have he' : C * (massEnergy ζ + gradientEnergy ζ) ≤ C/η * r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_assoc,mul_comm _ η]
    exact mul_le_mul_of_nonneg_left he hC.le
  have hd : directionNorm σ ((by decide : 2 ≤ 4).trans hs) X ζ ≤ 1 + C/η * r := by
    have hnn : 0 ≤ 1 + C/η * r := by positivity
    apply Seminorm.finset_sup_apply_le hnn
    rintro ⟨x,a⟩ _
    apply (ContinuousMap.norm_le _ hnn).mpr
    intro y
    change |fieldTrace ζ x a y| ≤ _
    have hb := ht ζ x a y y.property
    have hi : (if a.val = 0 then massEnergy ζ else 0) ≤ massEnergy ζ := by
      split
      · exact le_rfl
      · exact hm
    have hb' := (hb.trans (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hC.le)).trans he'
    nlinarith only [hb',sq_nonneg (|fieldTrace ζ x a y|-1)]
  have hw : H + directionNorm σ ((by decide : 2 ≤ 4).trans hs) X ζ ≤ L * (1+r) := by
    unfold L
    linarith only [hd,show 0 ≤ C/η by positivity,show 0 ≤ H*r by positivity,hr]
  have hf := Real.pow_div_factorial_le_exp (1+r) (by positivity) 5
  rw [div_le_iff₀ (by positivity),Real.exp_add] at hf
  refine (pow_le_pow_left₀ (add_nonneg hH'.le (apply_nonneg _ _)) hw 5).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hf (pow_nonneg hL.le 5)).trans_eq ?_
  rw [fluctReg,largeReg,← Real.exp_add (κ * gradientEnergy ζ) (α * massEnergy ζ)]
  unfold r
  ring

private lemma joint_dominates {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {κ : ℝ}
    (hκ : 0 < κ) (α : ℝ) (ζ φ : Field σ hσ X) :
    fluctReg κ α ζ ≤ jointReg κ α ζ φ := by
  have h (ψ : Field σ hσ X) : 1 ≤ largeReg κ ψ :=
    Real.one_le_exp_iff.mpr (mul_nonneg hκ.le (gradient_nn _))
  exact le_mul_of_one_le_left (by unfold fluctReg largeReg; positivity)
    (one_le_mul_of_one_le_of_one_le (h _) (h _))

private lemma divide {t u D R : ℝ} {A : ℝ≥0∞} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hD : 0 ≤ D) (hR : 0 < R) {w : ℝ} (hw : w ≤ D*R)
    (ha : A ≤ ENNReal.ofReal (t*u*w)) :
    A / ENNReal.ofReal R ≤ ENNReal.ofReal (t * D * u) := by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ha.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hw
    (mul_nonneg ht hu)).trans_eq (by ring)))

end Regulators

end PEstimate

open PEstimate

/-- B4 在 `λ = 1` 处的联合范数及涨落范数。 -/
theorem localP_uniform (n σ : ℕ) (hs : 4 ≤ σ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (κ α₀ H : ℝ), 0 < κ → 0 < α₀ → 1 ≤ H →
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (l : Blk) (g m : ℂ) (b b' d h hstar α : ℝ), 0 < d → d ≤ d₀ →
    d / 2 ≤ g.re → ‖g‖ ≤ 3 * d → ‖m‖ ≤ d → |b| ≤ B → |b'| ≤ B →
    0 < h → d * h^4 ≤ c₀^4 → 0 < hstar → hstar ≤ H → α₀ ≤ α →
    let f := localP (σ := σ) (hσ := (by decide : 2 ≤ 4).trans hs) (l := l) g m b b'
    Order.jointNorm n h κ α f ≤ ENNReal.ofReal (C * d ^ (1/4 : ℝ)) ∧
    Order.fluctNorm n hstar κ α f ≤ ENNReal.ofReal (C * d) := by
  let c := (PotentialEstimate.scale n B)⁻¹
  have hc : 0 < c := inv_pos.mpr (zero_lt_one.trans_le (PotentialEstimate.scale_one n hB))
  have hc' : c ≤ 1 := inv_le_one_of_one_le₀ (PotentialEstimate.scale_one n hB)
  refine ⟨c,hc,?_⟩
  intro κ α₀ H hκ hα hH
  obtain ⟨D,hD,hreg⟩ := polynomial_regulator σ hs hκ hα hH
  have hH' := zero_lt_one.trans_le hH
  have hp := zero_lt_two.trans_le (price_two n)
  have hB' := zero_lt_one.trans_le hB
  have ht : 0 < 8 * price n * poly B := by unfold poly; positivity
  refine ⟨_,mul_pos ht hD,c^4/H^4,by positivity,?_⟩
  intro l g m b b' d h hstar α hd hd₀ hr hg hm hb hb' hh hh₀ hstar₀ hstarH ha
  let hσ := (by decide : 2 ≤ 4).trans hs
  let P := directionNorm σ hσ {l}
  have hZ (ζ : Field σ hσ {l}) : 1 ≤ H + P ζ := hH.trans (le_add_of_nonneg_right (apply_nonneg _ _))
  have hz (ζ : Field σ hσ {l}) : P ζ ≤ H + P ζ := le_add_of_nonneg_left hH'.le
  have T : TraceBound σ hσ {l} := by
    apply traceBound_of_B2 hκ.le (hα.trans_le ha).le hD.le
    intro ζ
    exact ((hz ζ).trans (le_self_pow₀ (hZ ζ) (by decide : 5 ≠ 0))).trans (hreg ha ζ)
  have hd' := hd₀.trans (div_le_self (pow_nonneg hc.le 4) (one_le_pow₀ hH))
  have hstar' : d * hstar^4 ≤ c^4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hstar₀.le hstarH 4) hd.le).trans
      ((le_div_iff₀ (by positivity)).mp hd₀)
  constructor
  · refine iSup_le fun ζ => iSup_le fun φ => ?_
    let s := d^(1/4 : ℝ)
    have hs₀ : 0 < s := by unfold s; positivity
    have hs₄ : s^4 = d := by
      unfold s
      rw [← Real.rpow_mul_natCast hd.le]
      norm_num
    have hs₁ : s ≤ 1 := by
      apply (pow_le_pow_iff_left₀ hs₀.le zero_le_one (by decide : 4 ≠ 0)).mp
      rw [hs₄,one_pow]
      exact hd'.trans (pow_le_one₀ hc.le hc')
    have hsh : s*h ≤ H + P ζ := by
      refine le_trans ?_ (hc'.trans (hZ ζ))
      apply (pow_le_pow_iff_left₀ (mul_pos hs₀ hh).le hc.le (by decide : 4 ≠ 0)).mp
      rw [mul_pow,hs₄]
      exact hh₀
    have hi := pointwise n T hB hd hd' hr hg hm hb hb' hh hh₀ (hZ ζ) hs₀ hs₁
      hsh ζ φ (hz ζ) (Or.inl hs₄)
    rw [show d/s^3 = s by rw [div_eq_iff (by positivity),← hs₄]; ring] at hi
    have hj : 0 < jointReg κ α ζ φ := by unfold jointReg fluctReg largeReg; positivity
    exact divide ht.le hs₀.le hD.le hj ((hreg ha ζ).trans
      (mul_le_mul_of_nonneg_left (joint_dominates hκ α ζ φ) hD.le)) hi
  · refine iSup_le fun ζ => ?_
    have hsh : 1*hstar ≤ H + P ζ := by
      rw [one_mul]
      exact hstarH.trans (le_add_of_nonneg_right (apply_nonneg _ _))
    have hi := pointwise n T hB hd hd' hr hg hm hb hb' hstar₀ hstar' (hZ ζ)
      zero_lt_one le_rfl hsh ζ 0 (hz ζ) (Or.inr rfl)
    rw [one_pow,div_one] at hi
    exact divide ht.le hd.le hD.le (by unfold fluctReg largeReg; positivity) (hreg ha ζ) hi

end
end ConformalPhi4.BMS
