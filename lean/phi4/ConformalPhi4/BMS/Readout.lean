import ConformalPhi4.BMS.LocalParameters
import ConformalPhi4.WardCoverBound

/-! 附录 A，式 (RF)。常数、坐标及其和在小集上的 C² 范数一致有界。
以下估计不使用粗块原点的位置。 -/

open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1000000

namespace Readout
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

lemma probes (hL : 0 < L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) :
    let e := restrictSmooth σ hσ X (cst 1)
    let y := fun i => restrictSmooth σ hσ X (crdF i (bar X i))
    q e ≤ 16 ∧ ∀ i, q (y i) ≤ 16 ∧ q (e+y i) ≤ 16 := by
  intro e y
  have he : q e ≤ 1 := directionNorm_restrict_le _ zero_le_one
    fun x _ => (C2_cst x.pos 1).trans_eq abs_one
  refine ⟨he.trans (by norm_num),fun i => ?_⟩
  have hy : q (y i) ≤ 15 := by
    apply directionNorm_restrict_le _ (by norm_num)
    intro x hm
    refine C2_le _ (by norm_num) fun a _ z hz => ?_
    rcases pa_crd a i (bar X i) with ha | ⟨r,hr,ha⟩
    · rw [ha]
      change |z i - bar X i| ≤ 15
      have hc : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hx.1.1)
      have hdist : |(x.pos i:ℝ) - bar X i| ≤ 14 := by
        have eq : (x.pos i:ℝ) - bar X i =
            (∑ w ∈ X, ((x.pos i:ℝ) - w.pos i)) / X.card := by
          rw [bar,sum_sub_distrib,sum_const,nsmul_eq_mul]; field_simp
        rw [eq,abs_div,abs_of_pos hc,div_le_iff₀ hc]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum fun w hw => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])
        have h := small_near hL hx.1 h8 hx.2 hm hw i
        rw [abs_sub_comm] at h
        exact_mod_cast h
      exact (abs_sub_le _ (x.pos i : ℝ) _).trans (by linarith [mem_cube.mp hz i])
    · rw [ha]
      exact hr.trans (by norm_num)
  exact ⟨hy.trans (by norm_num),(map_add_le_add q e _).trans (by linarith)⟩

def J (f : V → ℂ) (j : ℕ) (v : V) := iteratedDeriv j (fun t : ℝ => f (t • v)) 0

lemma jet_eval (hn : 9 ≤ n) {f : V → ℂ} (hf : ContDiff ℝ n f)
    {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hb : zeroFieldNorm n t f ≤ ENNReal.ofReal s)
    (j : ℕ) (hj : j ≤ 4) (v : V) (hv : q v ≤ 16) :
    t^j * ‖J f j v‖ ≤ 24*16^4*s := by
  let u := (16:ℝ)⁻¹ • v
  have hu : q u ≤ 1 := by
    rw [show u = (16:ℝ)⁻¹ • v from rfl,map_smul_eq_mul,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  let D := iteratedFDeriv ℝ j f 0
  have hD : ENNReal.ofReal ‖D (fun _ => u)‖ ≤ sharp q D :=
    le_iSup (fun z : Fin j → {u : V // q u ≤ 1} =>
      ENNReal.ofReal ‖D (fun i => (z i).val)‖) (fun _ => ⟨u,hu⟩)
  have hterm : ENNReal.ofReal (t^j/j.factorial) * sharp q D ≤ ENNReal.ofReal s :=
    (single_le_sum (f := fun k => ENNReal.ofReal (t^k/k.factorial) *
      sharp q (iteratedFDeriv ℝ k f 0)) (fun _ _ => zero_le) (mem_range.mpr (by omega))).trans hb
  have he := (mul_le_mul_of_nonneg_left hD zero_le).trans hterm
  rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff hs,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he
  have ht' : J f j v = D (fun _ => v) := by
    have h9 := hf.of_le (show (9 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
    simpa only [zero_add,J,D] using iteratedDeriv_affine h9 0 v (j := j) (by omega)
  have hu' : (16:ℝ) • u = v := smul_inv_smul₀ (by norm_num) _
  rw [ht',← hu',ContinuousMultilinearMap.map_smul_univ,prod_const,card_univ,
    Fintype.card_fin,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hfac : (j.factorial:ℝ) ≤ 24 := by
    exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ 24)
  rw [mul_left_comm]
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hj)
    (he.trans (mul_le_mul_of_nonneg_left hfac hs)) (by positivity) (by positivity)).trans_eq ?_
  ring

def price (B : ℝ) := 576 * (1 + B)^2
def charge (B : ℝ) :=
  let p := price B
  Real.exp p * (1 + 6*p + p + 3*p^2)

lemma price_pos {B : ℝ} (hB : 0 < B) : 0 < price B := by unfold price; positivity

lemma charge_pos {B : ℝ} (hB : 0 < B) : 0 < charge B := by
  have := price_pos hB
  unfold charge
  dsimp
  positivity

private lemma potential_bounds {B d t b : ℝ} (hB : 0 < B) (hb : |b| ≤ B)
    {k : ℕ} (hk : k ≤ 8) {g m : ℂ} (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (ht : 1 ≤ t) (hd : d*t^4 ≤ 1) :
    ‖(k:ℂ) * (3*g*(b:ℂ)^2 - m*b)‖ ≤ price B ∧
    t^2 * ‖2*(k:ℂ)*(m - 6*g*b)‖ ≤ price B ∧
    t^4 * ‖24*(k:ℂ)*g‖ ≤ price B := by
  have hd₀ := (norm_nonneg _).trans hm
  have h₀ : d ≤ 1 := (le_mul_of_one_le_right hd₀ (one_le_pow₀ ht)).trans hd
  have h₂ : t^2 * d ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 2 ≤ 4)) hd₀).trans hd
  have hk' : (k:ℝ) ≤ 8 := by exact_mod_cast hk
  have hb₂ : b^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hp : 0 < t := zero_lt_one.trans_le ht
  unfold price
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul,Complex.norm_natCast]
    refine (mul_le_mul hk' (norm_sub_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    calc
      _ ≤ 8*(3*(3*1)*B^2+1*B) := by
        gcongr 8 * (?_ * ?_ + ?_ * ?_) <;> linarith
      _ ≤ _ := by nlinarith
  · rw [norm_mul, norm_mul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_sub_le _ _) (by positivity)) (sq_nonneg t)).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    calc
      _ ≤ t^2*(2*8*(d+6*(3*d)*B)) := by gcongr
      _ = 16*(t^2*d)*(1+18*B) := by ring
      _ ≤ 16*1*(1+18*B) := by gcongr
      _ ≤ _ := by nlinarith
  · rw [norm_mul,norm_mul,Complex.norm_natCast]
    norm_num
    refine le_trans (b := t^4*(24*8*(3*d))) (by gcongr) ?_
    nlinarith

theorem scalars {B d t b S : ℝ} (hB : 0 < B) (hb : |b| ≤ B)
    {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ 8) {g m : ℂ} (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (ht : 1 ≤ t) (hd : d*t^4 ≤ 1) (hS : 0 ≤ S)
    {r₀ r₂ r₄ : ℂ} {mix : Fin 3 → ℂ} (h₀ : ‖r₀‖ ≤ S) (h₂ : t^2*‖r₂‖ ≤ S)
    (h₄ : t^4*‖r₄‖ ≤ S) (hmix : ∀ i, t^2*‖mix i‖ ≤ S) :
    let a := remainderCoefficients k g m b r₀ r₂ r₄ mix
    t^4*‖a 0‖ ≤ charge B*S ∧ t^2*‖a 1‖ ≤ charge B*S ∧
    ‖a 5‖ ≤ charge B*S ∧ ∀ i : Fin 3, t^2*‖a (i.castAdd 3 + 2)‖ ≤ charge B*S := by
  let V₀ := (k:ℂ) * (3*g*(b:ℂ)^2 - m*b)
  let V₂ := 2*(k:ℂ)*(m - 6*g*b)
  let V₄ := 24*(k:ℂ)*g
  let z := Complex.exp V₀ / (k:ℂ)
  let p := price B
  have hp : 0 < p := price_pos hB
  obtain ⟨hv₀,hv₂,hv₄⟩ := potential_bounds hB hb hk hg hm ht hd
  have hz : ‖z‖ ≤ Real.exp p := by
    rw [show z = Complex.exp V₀ / (k:ℂ) from rfl,norm_div,Complex.norm_natCast,Complex.norm_exp]
    exact (div_le_self (Real.exp_pos _).le (by exact_mod_cast hk₀ : (1:ℝ) ≤ k)).trans
      (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hv₀))
  have hz' : Real.exp p ≤ charge B := by
    exact le_mul_of_one_le_right (Real.exp_pos _).le (by
      change 1 ≤ 1+6*p+p+3*p^2
      nlinarith)
  have h₁ : t^2*‖r₂ + r₀*V₂‖ ≤ (1 + 6*p + p + 3*p^2)*S := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
    rw [norm_mul]
    have hv : t^2*‖V₂‖ ≤ p := hv₂
    have H := mul_le_mul h₀ hv (by positivity) hS
    nlinarith [mul_nonneg hp.le hS,mul_nonneg (sq_nonneg p) hS]
  have h₃ : t^4 * ‖r₄ + 6*r₂*V₂ + r₀*V₄ + 3*r₀*V₂^2‖ ≤ (1+6*p+p+3*p^2)*S := by
    have hv : t^2*‖V₂‖ ≤ p := hv₂
    have hw : t^4*‖V₄‖ ≤ p := hv₄
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _))
      (by positivity)).trans ?_
    simp only [norm_mul,norm_pow]
    norm_num
    linarith only [h₄,mul_le_mul h₂ hv (by positivity) hS,mul_le_mul h₀ hw (by positivity) hS,
      mul_le_mul h₀ (pow_le_pow_left₀ (by positivity) hv 2) (sq_nonneg _) hS]
  have aux {m : ℕ} {r w : ℂ} (hw : 1 ≤ ‖w‖)
      (hr : t^m * ‖r‖ ≤ (1+6*p+p+3*p^2)*S) : t^m * ‖z / w * r‖ ≤ charge B*S := by
    rw [norm_mul,norm_div,mul_left_comm]
    exact (mul_le_mul ((div_le_self (norm_nonneg z) hw).trans hz) hr
      (mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)) (Real.exp_pos _).le).trans_eq
        (mul_assoc _ _ _).symm
  intro a
  refine ⟨aux (w := 24) (by norm_num) h₃,aux (w := 2) (by norm_num) h₁,?_,?_⟩
  · change ‖z * r₀‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hz.trans hz') h₀ (norm_nonneg _) (charge_pos hB).le
  · intro i
    have he : a (i.castAdd 3 + 2) = z * mix i := by fin_cases i <;> rfl
    rw [he,norm_mul,mul_left_comm]
    exact mul_le_mul (hz.trans hz') (hmix i) (by positivity) (charge_pos hB).le

def cost (B : ℝ) := charge B * (2 * (24*16^4))

lemma cost_pos {B : ℝ} (hB : 0 < B) : 0 < cost B :=
  mul_pos (charge_pos hB) (by norm_num)

theorem bound (hn : 9 ≤ n) (hL : 0 < L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
    {P : Measure Sm} {R : V → ℂ} {g m : ℂ} {B d t b S : ℝ}
    (hB : 0 < B) (hb : |b| ≤ B) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    (ht : 1 ≤ t) (hd : d*t^4 ≤ 1) (hS : 0 ≤ S)
    (hf : ContDiff ℝ n (averagedR P (restrictSmooth σ hσ X) R))
    (hj : zeroFieldNorm n t (averagedR P (restrictSmooth σ hσ X) R) ≤ ENNReal.ofReal S) :
    let a := extractR P (restrictSmooth σ hσ X) R g m b
    t^4*‖a 0‖ ≤ cost B*S ∧ t^2*‖a 1‖ ≤ cost B*S ∧
    ‖a 5‖ ≤ cost B*S ∧ ∀ i : Fin 3, t^2*‖a (i.castAdd 3 + 2)‖ ≤ cost B*S := by
  let f := averagedR P (restrictSmooth σ hσ X) R
  let e := restrictSmooth σ hσ X (cst 1)
  let y := fun i => restrictSmooth σ hσ X (crdF i (bar X i))
  let mix := fun i => (J f 2 (e + y i) - J f 2 e - J f 2 (y i)) / 2
  let W := 24*16^4*S
  have hw : 0 ≤ W := by unfold W; positivity
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨he,hy⟩ := probes (hσ := hσ) hL hx h8
  have h (j) (h4 : j ≤ 4) (v) (hv : q v ≤ 16) : t^j * ‖J f j v‖ ≤ W :=
    jet_eval hn hf ht' hS hj j h4 v hv
  have h₀ := h 0 (by decide) e he
  rw [pow_zero,one_mul] at h₀
  have hmix (i) : t^2 * ‖mix i‖ ≤ 2*W := by
    unfold mix
    rw [norm_div,Complex.norm_ofNat,mul_div_assoc',div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have hu := (norm_sub_le (J f 2 (e+y i) - J f 2 e) (J f 2 (y i))).trans
      (add_le_add_left (norm_sub_le _ _) _)
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t), h 2 (by decide) (e+y i) (hy i).2,
      h 2 (by decide) e he,h 2 (by decide) (y i) (hy i).1,hw]
  have hs : W ≤ 2*W := by linarith
  have hcoef := scalars hB hb (card_pos.mpr hx.1.1) h8 hg hm ht hd (show 0 ≤ 2*W by positivity)
    (h₀.trans hs) ((h 2 (by decide) e he).trans hs) ((h 4 le_rfl e he).trans hs) hmix
  intro a
  rw [show cost B*S = charge B*(2*W) by unfold W cost; ring]
  exact hcoef

end Readout
end
end ConformalPhi4.BMS.Order
