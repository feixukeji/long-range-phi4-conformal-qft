import ConformalPhi4.BMSTraceBound
import ConformalPhi4.WardJetProduct
import ConformalPhi4.UV.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! 附录 A，B3。把势视为闭块上连续函数的积分。对连续函数求导后再作
点值评价，就能用一元 Wick 多项式控制任意混合方向。

令 `K = 4 * (1 + n * 2^n) * cost B`。逐点把零阶的低次项和每个正阶项
都控制在 `cost B * (d*t^4 + 1) / K` 内。取指数后，累积损失至多为
`(d * quarticOn Y φ + positiveBlocks X Y) / 4`。 -/

open MeasureTheory Finset
open scoped ENNReal ContDiff
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

namespace PotentialEstimate

open private BMS.dslot BMS.slot_eq BMS.slot_le BMS.slot_smooth from ConformalPhi4.WardJetProduct

section Exponent
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Seminorm ℝ E} {f : E → ℂ} {x : E} {h a : ℝ} {n : ℕ}

private def coeff (p : Seminorm ℝ E) (h : ℝ) (f : E → ℂ) (x : E) (j : ℕ) :=
  ENNReal.ofReal (h^j) * jetCoeff p f x j

private lemma exp_succ (hh : 0 ≤ h) (hf : ContDiff ℝ n f)
    (hb : ∀ k, 0 < k → k ≤ n → coeff p h f x k ≤ ENNReal.ofReal a)
    {j : ℕ} (hj : j+1 ≤ n) :
    coeff p h (fun y => Complex.exp (f y)) x (j+1) ≤
      (∑ i ∈ range (j+1), coeff p h (fun y => Complex.exp (f y)) x i) *
        ENNReal.ofReal (2^n * a) := by
  let u := fun y => Complex.exp (f y)
  have hf' : ContDiff ℝ (j+1 : ℕ) f := hf.of_le (by exact_mod_cast hj)
  have hu : ContDiff ℝ (j+1 : ℕ) u := hf'.cexp
  have hu' : ContDiff ℝ j u := hu.of_le (by simp)
  unfold coeff jetCoeff sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  let w := fun i => (v i).val
  let z := w (Fin.last j)
  have hz : p z ≤ 1 := (v _).property
  have he := BMS.slot_eq hu z x (le_refl j) (Fin.init w)
  unfold z at he
  rw [Fin.snoc_init_self] at he
  rw [← he]
  have hd : BMS.dslot u z = fun y => u y * BMS.dslot f z y := by
    funext y
    unfold BMS.dslot u
    rw [(hf'.differentiable (by simp) y).hasFDerivAt.cexp.fderiv]
    rfl
  have hv (i) : p (Fin.init w i) ≤ 1 := (v i.castSucc).property
  have ht := sharp_eval_le (iteratedFDeriv ℝ j (BMS.dslot u z) x) (Fin.init w) hv
  rw [hd] at ht ⊢
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (jetCoeff_mul_le p hu' (BMS.slot_smooth hf' z) x)) zero_le).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hij := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc : (j.choose i : ℝ≥0∞) ≤ ENNReal.ofReal ((2:ℝ)^n) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
    exact_mod_cast (Nat.choose_le_two_pow j i).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ n by omega))
  have hs : ENNReal.ofReal (h^(j-i+1)) * jetCoeff p (BMS.dslot f z) x (j-i) ≤
      ENNReal.ofReal a :=
    (mul_le_mul_of_nonneg_left (BMS.slot_le hf' hz x (Nat.sub_le j i)) zero_le).trans
      (hb _ (Nat.succ_pos _) (by omega))
  change _ ≤ coeff p h u x i * _
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hc hs zero_le zero_le) zero_le)
  unfold coeff
  rw [show h^(j+1) = h^i * h^(j-i+1) by rw [← pow_add,show i+(j-i+1) = j+1 by omega],
    ENNReal.ofReal_mul (pow_nonneg hh _)]
  have swap (b c d e f : ℝ≥0∞) : b*c*(d*(e*f)) = b*e*(d*(c*f)) := by ac_rfl
  exact le_of_eq (swap ..)

/-- 去掉阶乘后，每个新阶至多是前面各阶之和的 `2^n * a` 倍。零阶保留精确值。 -/
private lemma exp_jet (hh : 0 ≤ h) (ha : 0 ≤ a) (hf : ContDiff ℝ n f)
    (hb : ∀ k, 0 < k → k ≤ n → coeff p h f x k ≤ ENNReal.ofReal a) :
    (∑ j ∈ range (n+1), ENNReal.ofReal (h^j / j.factorial) *
      jetCoeff p (fun y => Complex.exp (f y)) x j) ≤
      ENNReal.ofReal (Real.exp ((f x).re + n * (2^n * a))) := by
  let u := fun y => Complex.exp (f y)
  have H (m : ℕ) (hm : m ≤ n) : (∑ j ∈ range (m+1), coeff p h u x j) ≤
      ENNReal.ofReal (Real.exp ((f x).re + m * (2^n * a))) := by
    induction m with
    | zero =>
      simp only [zero_add,sum_range_one,coeff,pow_zero,ENNReal.ofReal_one,one_mul,
        Nat.cast_zero,zero_mul,add_zero]
      refine iSup_le fun v => ?_
      rw [iteratedFDeriv_zero_apply,Complex.norm_exp]
    | succ m ih =>
      rw [sum_range_succ]
      refine (add_le_add le_rfl (exp_succ hh hf hb hm)).trans ?_
      rw [← mul_one_add,Nat.cast_succ,add_mul,one_mul,← add_assoc,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul (ih (by omega)) ?_ zero_le zero_le
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [add_comm]; exact Real.add_one_le_exp _)
  refine le_trans (sum_le_sum fun j _ => ?_) (H n le_rfl)
  have hj : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (div_le_self (pow_nonneg hh j) hj)) zero_le

end Exponent

section Scalar

private def quad (g m : ℂ) (b : ℝ) := ((6*b:ℝ):ℂ) * g - m
private def vacuum (g m : ℂ) (b : ℝ) := (b:ℂ)*m - ((3*b^2:ℝ):ℂ)*g

private def W (g m : ℂ) (b t : ℝ) :=
  vacuum g m b + (t^4 • (-g) + t^2 • quad g m b)

private lemma W_eq (g m : ℂ) (b t : ℝ) :
    W g m b t = -(g * (wick4 b t : ℂ) + m * (wick2 b t : ℂ)) := by
  unfold W vacuum quad wick4 wick2
  simp only [Complex.real_smul]
  push_cast
  ring

private lemma W_smooth (g m : ℂ) (b : ℝ) (j : ℕ) : ContDiff ℝ j (W g m b) :=
  contDiff_const.add (((contDiff_id.pow 4).smul contDiff_const).add
    ((contDiff_id.pow 2).smul contDiff_const))

private def cost (B : ℝ) := 10000 * B^2

variable {g m : ℂ} {b d B K h t R : ℝ}

private lemma coefficients (hB : 1 ≤ B) (hd : 0 ≤ d) (hg : ‖g‖ ≤ 3*d)
    (hm : ‖m‖ ≤ d) (hb : |b| ≤ B) :
    ‖quad g m b‖ ≤ 20*B^2*d ∧ ‖vacuum g m b‖ ≤ 20*B^2*d := by
  have hB' := zero_le_one.trans hB
  have hB2 : B ≤ B^2 := by nlinarith
  have hBd := mul_le_mul_of_nonneg_right hB hd
  have hBd' := mul_le_mul_of_nonneg_right hB2 hd
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 6))
      hg (norm_nonneg _) (by positivity)
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by norm_num : (0:ℝ) ≤ 3))
      hg (norm_nonneg _) (by positivity)
    linarith [mul_le_mul hb hm (norm_nonneg _) hB']

private lemma monomial (hK : 1 ≤ K) (hh : 0 ≤ h) (hR : 1 ≤ R)
    (ht : |t| ≤ R) (hKh : K*h ≤ R) (a : ℂ) {k j : ℕ} (hk : k ≤ 4) (hj : 0 < j) :
    K * h^j * ‖iteratedDeriv j (fun x : ℝ => x^k • a) t‖ ≤ 256 * R^4 * ‖a‖ := by
  have hR' := zero_le_one.trans hR
  rw [iteratedDeriv_smul_const (contDiffAt_id.pow k),iteratedDeriv_pow,norm_smul,
    Real.norm_eq_abs,abs_mul,abs_pow,Nat.abs_cast]
  rcases le_or_gt j k with hjk | hjk
  · have hdesc : (k.descFactorial j : ℝ) ≤ 256 := by
      have h₁ : k.descFactorial j ≤ 4^4 := (Nat.descFactorial_le_pow k j).trans
        ((Nat.pow_le_pow_left hk j).trans (Nat.pow_le_pow_right (by decide) (hjk.trans hk)))
      exact_mod_cast h₁
    have h₁ : K*h^j ≤ R^j := by
      refine le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK hj.ne') (pow_nonneg hh j)) ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hK) hh) hKh j
    calc
      _ ≤ R^j * (256 * R^(k-j) * ‖a‖) := by gcongr
      _ = 256 * R^k * ‖a‖ := by
        rw [show R^k = R^j * R^(k-j) by rw [← pow_add,Nat.add_sub_of_le hjk]]
        ring
      _ ≤ _ := by gcongr
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjk,Nat.cast_zero,zero_mul,zero_mul,mul_zero]
    positivity

/-- 用 `R = max |t| (max K (K*h))` 同时控制小场和大场。
正阶导数至少带一个 `h`，可用 `K*h ≤ R` 取得因子 `1/K`。 -/
private lemma scalar (hB : 1 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hr : d / 2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B)
    (hh : 0 ≤ h) (hdK : d * K^4 ≤ 1) (hhK : d * (K*h)^4 ≤ 1) (t : ℝ) :
    K * ((W g m b t).re + d/2*t^4) ≤ cost B * (d*t^4+1) ∧
    ∀ j : ℕ, 0 < j → K * h^j * ‖iteratedDeriv j (W g m b) t‖ ≤ cost B * (d*t^4+1) := by
  let R := max |t| (max K (K*h))
  have ht : |t| ≤ R := le_max_left ..
  have hKR : K ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hKh : K*h ≤ R := (le_max_right ..).trans (le_max_right ..)
  have hR := hK.trans hKR
  have hK' := zero_le_one.trans hK
  have hR' := zero_le_one.trans hR
  have hq : d * R^4 ≤ d*t^4+1 := by
    unfold R
    rcases le_total |t| (max K (K*h)) with he|he
    · rw [max_eq_right he]
      rcases le_total K (K*h) with he|he
      · rw [max_eq_right he]; exact hhK.trans (le_add_of_nonneg_left (by positivity))
      · rw [max_eq_left he]; exact hdK.trans (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_left he,show |t|^4 = t^4 by rw [show 4 = 2*2 by decide,pow_mul,pow_mul,sq_abs]]
      linarith
  obtain ⟨h₂,h₀⟩ := coefficients hB hd hg hm hb
  have hc := mul_le_mul_of_nonneg_left hq (show 0 ≤ cost B by unfold cost; positivity)
  have hB2 : 1 ≤ B^2 := one_le_pow₀ hB
  have hgd : ‖-g‖ ≤ 3*B^2*d := by
    rw [norm_neg]; nlinarith [mul_le_mul_of_nonneg_right hB2 hd]
  constructor
  · have hr' : (W g m b t).re + d/2*t^4 ≤ ‖vacuum g m b‖ + t^2 * ‖quad g m b‖ := by
      simp only [W,Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,Complex.neg_re]
      linarith [Complex.re_le_norm (vacuum g m b),mul_le_mul_of_nonneg_left
        (Complex.re_le_norm (quad g m b)) (sq_nonneg t),
        mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ t^4)]
    refine (mul_le_mul_of_nonneg_left hr' hK').trans (le_trans ?_ hc)
    have ht2 : t^2 ≤ R^2 := by rw [← sq_abs]; gcongr
    calc
      _ ≤ R * (20*B^2*d + R^2 * (20*B^2*d)) := by gcongr
      _ = 20*B^2*d * (R + R^3) := by ring
      _ ≤ 20*B^2*d * (R^4 + R^4) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (le_self_pow₀ hR (by decide : 4 ≠ 0))
          (pow_le_pow_right₀ hR (by decide : 3 ≤ 4))) (by positivity)
      _ ≤ cost B * (d * R^4) := by
        unfold cost; linarith only [show 0 ≤ B^2*d*R^4 by positivity]
  · intro j hj
    have h₄' : ContDiffAt ℝ j (fun x : ℝ => x^4 • (-g)) t :=
      (contDiffAt_id.pow 4).smul contDiffAt_const
    have h₂' : ContDiffAt ℝ j (fun x : ℝ => x^2 • quad g m b) t :=
      (contDiffAt_id.pow 2).smul contDiffAt_const
    unfold W
    rw [iteratedDeriv_const_add hj,iteratedDeriv_fun_add h₄' h₂']
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    refine (add_le_add (monomial hK hh hR ht hKh _ (by decide) hj)
      (monomial hK hh hR ht hKh _ (by decide) hj)).trans (le_trans ?_ hc)
    refine (add_le_add (mul_le_mul_of_nonneg_left hgd (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
    unfold cost; linarith only [show 0 ≤ B^2*d*R^4 by positivity]

end Scalar

section Integration

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {Y : Set E3}
local notation "V" => Field σ hσ X

private def point (l : Blk) (y : E3) : ↥(cube l.pos) :=
  if hy : y ∈ cube l.pos then ⟨y,hy⟩ else ⟨_,ctr_mem l.pos⟩

private lemma int_eval (l : Blk) (Y : Set E3) (f : C(↥(cube l.pos), ℂ)) :
    IntegrableOn (fun y => f (point l y)) (Y ∩ cb l) := by
  have hc : ContinuousOn (fun y => f (point l y)) (cube l.pos) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun y => by simp [point,y.property]
  exact (hc.integrableOn_compact (cube_compact _)).mono_set fun _ hy => cb_sub_cube hy.2

private def integrate (l : Blk) (Y : Set E3) : C(↥(cube l.pos), ℂ) →L[ℝ] ℂ := by
  let L : C(↥(cube l.pos), ℂ) →ₗ[ℝ] ℂ :=
    { toFun f := ∫ y in Y ∩ cb l, f (point l y)
      map_add' f g := integral_add (int_eval l Y f) (int_eval l Y g)
      map_smul' c f := integral_smul c _ }
  refine L.mkContinuous (volume.real (Y ∩ cb l)) fun f => ?_
  rw [mul_comm]
  exact norm_setIntegral_le_of_norm_le_const
    ((measure_mono (Set.inter_subset_right (s := Y) (t := cb l))).trans_lt
      (by rw [cb_vol]; simp)) (fun _ _ => ContinuousMap.norm_coe_le_norm _ _)

private def piece (Y : Set E3) (g m : ℂ) (b : ℝ) (x : X) (φ : V) :=
  ∫ y in Y ∩ cb x.val, W g m b (fieldTrace φ x (zeroIndex 2) y)

private lemma minus_potential (Y : Set E3) (g m : ℂ) (b : ℝ) :
    (fun ψ : V => -potential Y g m b ψ) = fun ψ => ∑ x : X, piece Y g m b x ψ := by
  funext ψ
  simp only [piece,W_eq,integral_neg,sum_neg_distrib,potential]

/-- 点值和积分都是闭块连续函数空间上的有界线性映射，故与各阶混合导数交换。 -/
private lemma piece_formula (T : TraceBound σ hσ X) (hY : MeasurableSet Y)
    (g m : ℂ) (b : ℝ) (x : X) (j : ℕ) :
    ContDiff ℝ j (piece (hσ := hσ) Y g m b x) ∧
      ∀ (φ : V) (v : Fin j → V), iteratedFDeriv ℝ j (piece Y g m b x) φ v =
        ∫ y in Y ∩ cb x.val, (∏ i, fieldTrace (v i) x (zeroIndex 2) y) •
          iteratedDeriv j (W g m b) (fieldTrace φ x (zeroIndex 2) y) := by
  obtain ⟨M,_,hM⟩ := T
  let R : V →L[ℝ] C(↥(cube x.val.pos), ℝ) :=
    (traceL x (zeroIndex 2)).mkContinuous M fun v =>
      (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr
        (fun y => trace_le_direction v x _ y.property) |>.trans (hM v)
  let A := (Complex.ofRealCLM.compLeftContinuous ℝ ↥(cube x.val.pos)).comp R
  let F : V → C(↥(cube x.val.pos), ℂ) := fun ψ =>
    ContinuousMap.const _ (vacuum g m b) + ((A ψ)^4 * ContinuousMap.const _ (-g) +
      (A ψ)^2 * ContinuousMap.const _ (quad g m b))
  have hF : ContDiff ℝ j F := contDiff_const.add
    (((A.contDiff.pow 4).mul contDiff_const).add ((A.contDiff.pow 2).mul contDiff_const))
  have e (ψ : V) (z : ↥(cube x.val.pos)) : F ψ z = W g m b (R ψ z) := by
    simp only [F,ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.mul_apply,
      ContinuousMap.pow_apply,W,Complex.real_smul,Complex.ofReal_pow]
    rfl
  let L := integrate x.val Y
  have eL : piece (hσ := hσ) Y g m b x = L ∘ F := by
    funext ψ
    change _ = ∫ y in Y ∩ cb x.val, F ψ (point x.val y)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hY.inter (cb_meas x.val))] with y hy
    rw [e,point,dif_pos (cb_sub_cube hy.2)]
    rfl
  rw [eL]
  refine ⟨L.contDiff.comp hF, fun φ v => ?_⟩
  rw [L.iteratedFDeriv_comp_left hF.contDiffAt le_rfl]
  change (∫ y in Y ∩ cb x.val, (iteratedFDeriv ℝ j F φ v) (point x.val y)) = _
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (hY.inter (cb_meas x.val))] with y hy
  let z : ↥(cube x.val.pos) := ⟨y,cb_sub_cube hy.2⟩
  let D : C(↥(cube x.val.pos), ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ z
  let P : V →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ z).comp R
  have eD : D ∘ F = W g m b ∘ P := funext fun ψ => e ψ z
  have eq := congrArg (fun f : V → ℂ => iteratedFDeriv ℝ j f φ v) eD
  rw [D.iteratedFDeriv_comp_left hF.contDiffAt le_rfl,
    P.iteratedFDeriv_comp_right (W_smooth g m b j) _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at eq
  rw [point,dif_pos (cb_sub_cube hy.2)]
  exact eq

private def fourth (Y : Set E3) (φ : V) (x : X) :=
  ∫ y in Y ∩ cb x.val, fieldTrace φ x (zeroIndex 2) y ^ 4

variable {g m : ℂ} {b d B K h : ℝ}

private lemma piece_bound (T : TraceBound σ hσ X) (hY : MeasurableSet Y)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hr : d / 2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B)
    (hh : 0 ≤ h) (hdK : d * K^4 ≤ 1) (hhK : d * (K*h)^4 ≤ 1) (φ : V) (x : X) :
    let A := cost B * (d * fourth Y φ x + volume.real (Y ∩ cb x.val))
    K * ((piece Y g m b x φ).re + d/2 * fourth Y φ x) ≤ A ∧
    ∀ j : ℕ, 0 < j → ∀ v : Fin j → V, (∀ i, directionNorm σ hσ X (v i) ≤ 1) →
      K * h^j * ‖iteratedFDeriv ℝ j (piece Y g m b x) φ v‖ ≤ A := by
  let S := Y ∩ cb x.val
  let t := fieldTrace φ x (zeroIndex 2)
  have hs : S ⊆ cube x.val.pos := fun _ hy => cb_sub_cube hy.2
  have ht : ContinuousOn t (cube x.val.pos) := ((fieldHasTraces φ).1 x _).1
  have h₄ : IntegrableOn (fun y => t y ^ 4) S :=
    ((ht.pow 4).integrableOn_compact (cube_compact _)).mono_set hs
  have hw : IntegrableOn (fun y => W g m b (t y)) S :=
    (((W_smooth g m b 0).continuous.comp_continuousOn ht).integrableOn_compact
      (cube_compact _)).mono_set hs
  have hi : IntegrableOn (fun _ => (1:ℝ)) S :=
    integrableOn_const ((measure_mono hs).trans_lt (cube_compact _).measure_lt_top).ne
  have hc : IntegrableOn (fun y => cost B * (d*t y^4+1)) S :=
    ((h₄.const_mul d).add hi).const_mul _
  have he : cost B * (d * fourth Y φ x + volume.real S) =
      ∫ y in S, cost B * (d*t y^4+1) := by
    rw [integral_const_mul,integral_add (h₄.const_mul d) hi,integral_const_mul,
      setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hK' := zero_le_one.trans hK
  have hW := scalar hB hK hd hr hg hm hb hh hdK hhK
  dsimp only
  rw [he]
  constructor
  · have ha : (piece Y g m b x φ).re = ∫ y in S, (W g m b (t y)).re :=
      (integral_re hw).symm
    rw [ha]
    change K * (_ + d/2 * (∫ y in S, t y^4)) ≤ _
    have hw' : IntegrableOn (fun y => (W g m b (t y)).re) S := hw.re
    rw [← integral_const_mul,← integral_add hw' (h₄.const_mul (d/2)),← integral_const_mul]
    exact integral_mono ((hw'.add (h₄.const_mul (d/2))).const_mul _) hc fun y => (hW (t y)).1
  · intro j hj v hv
    rw [(piece_formula T hY g m b x j).2,← Real.norm_of_nonneg
      (mul_nonneg hK' (pow_nonneg hh j)),← norm_smul,← integral_smul]
    refine norm_integral_le_of_norm_le hc ?_
    filter_upwards [ae_restrict_mem (hY.inter (cb_meas x.val))] with y hy
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hK' (pow_nonneg hh j))]
    refine le_trans ?_ ((hW (t y)).2 j hj)
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_)
      (mul_nonneg hK' (pow_nonneg hh j))
    rw [Real.norm_eq_abs,abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _)
      (fun i _ => (trace_le_direction _ x _ (hs hy)).trans (hv i))

private lemma volume_sum_le (X : Finset Blk) (Y : Set E3) :
    ∑ x : X, volume.real (Y ∩ cb x.val) ≤ (positiveBlocks X Y : ℝ) := by
  rw [sum_coe_sort X (fun x => volume.real (Y ∩ cb x)),positiveBlocks,← sum_boole]
  refine sum_le_sum fun x _ => ?_
  split_ifs with he
  · refine (measureReal_mono Set.inter_subset_right (by rw [cb_vol]; simp)).trans_eq ?_
    rw [Measure.real,cb_vol,ENNReal.toReal_one]
  · rw [Measure.real,nonpos_iff_eq_zero.mp (not_lt.mp he),ENNReal.toReal_zero]

private lemma quartic_nonneg (Y : Set E3) (φ : V) : 0 ≤ quarticOn Y φ :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- 先按交集体积估计，再用正体积块数控制其和，因而也适用于零测集及空块集。 -/
private lemma action (T : TraceBound σ hσ X) (hY : MeasurableSet Y)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ d)
    (hr : d / 2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B)
    (hh : 0 ≤ h) (hdK : d * K^4 ≤ 1) (hhK : d * (K*h)^4 ≤ 1) (φ : V) :
    let f := fun ψ : V => -potential Y g m b ψ
    let a := cost B * (d * quarticOn Y φ + positiveBlocks X Y) / K
    (∀ j : ℕ, ContDiff ℝ j f) ∧ (f φ).re + d/2 * quarticOn Y φ ≤ a ∧
      ∀ j, 0 < j → coeff (directionNorm σ hσ X) h f φ j ≤ ENNReal.ofReal a := by
  have hp := piece_bound T hY hB hK hd hr hg hm hb hh hdK hhK φ
  have hK' := zero_lt_one.trans_le hK
  have hs : (∑ x : X, cost B * (d * fourth Y φ x + volume.real (Y ∩ cb x.val))) ≤
      cost B * (d * quarticOn Y φ + positiveBlocks X Y) := by
    rw [← mul_sum,sum_add_distrib,← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (volume_sum_le X Y))
      (by unfold cost; positivity)
  rw [minus_potential]
  refine ⟨fun j => ContDiff.sum fun x _ => (piece_formula T hY g m b x j).1,?_,?_⟩
  · rw [le_div_iff₀' hK',Complex.re_sum]
    change K * (_ + d/2 * ∑ x : X, fourth Y φ x) ≤ _
    rw [mul_sum,← sum_add_distrib,mul_sum]
    exact (sum_le_sum fun x _ => (hp x).1).trans hs
  · intro j hj
    unfold coeff jetCoeff sharp
    rw [ENNReal.mul_iSup]
    refine iSup_le fun v => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hh _)]
    apply ENNReal.ofReal_le_ofReal
    have he (x : X) (_ : x ∈ univ) : ContDiffAt ℝ j (piece Y g m b x) φ :=
      (piece_formula T hY g m b x j).1.contDiffAt
    rw [le_div_iff₀' hK',← mul_assoc,iteratedFDeriv_fun_sum_apply he,_root_.sum_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum]
    exact (sum_le_sum fun x _ => (hp x).2 j hj _ (fun i => (v i).property)).trans hs

end Integration

private def scale (n : ℕ) (B : ℝ) := 4 * (1 + n * (2:ℝ)^n) * cost B

private lemma scale_one (n : ℕ) {B : ℝ} (hB : 1 ≤ B) : 1 ≤ scale n B := by
  have hc : 1 ≤ cost B := by unfold cost; linarith [one_le_pow₀ hB (n := 2)]
  unfold scale
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_right (by positivity))) hc

private lemma absorb (n N : ℕ) {B d Q r : ℝ} (hB : 1 ≤ B)
    (hr : r + d/2 * Q ≤ cost B * (d*Q+N) / scale n B) :
    Real.exp (r + n * (2^n * (cost B * (d*Q+N) / scale n B))) ≤
      2^N * Real.exp (-(d/4)*Q) := by
  have hK := zero_lt_one.trans_le (scale_one n hB)
  have he : (1 + n * (2:ℝ)^n) * (cost B * (d*Q+N) / scale n B) = (d*Q+N)/4 := by
    rw [← mul_div_assoc,div_eq_div_iff hK.ne' (by norm_num)]
    unfold scale
    ring
  have hlog : 1/4 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    _ ≤ Real.exp (N * Real.log 2 + -(d/4)*Q) := by
      apply Real.exp_le_exp.mpr
      linarith only [he,hr,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)]
    _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]

private lemma stable_radius (n : ℕ) {B : ℝ} (hB : 1 ≤ B)
    {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (T : TraceBound σ hσ X)
    {Y : Set E3} (hY : MeasurableSet Y) {g m : ℂ} {b d h : ℝ}
    (hd : 0 < d) (hd' : d ≤ (scale n B)⁻¹ ^ 4) (hr : d / 2 ≤ g.re)
    (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B)
    (hh : 0 < h) (hh' : d * h^4 ≤ (scale n B)⁻¹ ^ 4) (φ : Field σ hσ X) :
    Order.fieldJet n h (fun ψ => Complex.exp (-potential Y g m b ψ)) φ ≤
      ENNReal.ofReal (2 ^ positiveBlocks X Y * Real.exp (-(d/4) * quarticOn Y φ)) := by
  have hK := scale_one n hB
  have hK' := zero_lt_one.trans_le hK
  have aux {u : ℝ} (hu : u ≤ (scale n B)⁻¹ ^ 4) : u * (scale n B)^4 ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (scale n B)^4)).trans_eq
    rw [← mul_pow, inv_mul_cancel₀ hK'.ne', one_pow]
  have hhK : d * (scale n B*h)^4 ≤ 1 := by
    rw [mul_pow,mul_comm ((scale n B)^4),← mul_assoc]
    exact aux hh'
  obtain ⟨hs,h₀,hj⟩ := action T hY hB hK hd.le hr hg hm hb hh.le (aux hd') hhK φ
  have hQ := quartic_nonneg Y φ
  have ha : 0 ≤ cost B * (d * quarticOn Y φ + positiveBlocks X Y) / scale n B := by
    unfold cost
    positivity
  exact (exp_jet hh.le ha (hs n) (fun j hj' _ => hj j hj')).trans
    (ENNReal.ofReal_le_ofReal (absorb n _ hB h₀))

end PotentialEstimate

open PotentialEstimate

/-- B3：在有限块集的任意可测部分上，两个半径和耦合的阈值可一致选取。 -/
theorem stable_potential_uniform (n : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk},
    TraceBound σ hσ X → ∀ (Y : Set E3), MeasurableSet Y → Y ⊆ blockRegion X →
    ∀ (g m : ℂ) (b d h hstar : ℝ), 0 < d → d ≤ d₀ → d / 2 ≤ g.re → ‖g‖ ≤ 3 * d →
    ‖m‖ ≤ d → |b| ≤ B → 0 < h → 0 < hstar → d * h ^ 4 ≤ c₀ ^ 4 →
    d * hstar ^ 4 ≤ c₀ ^ 4 →
    Order.StablePotential n (hσ := hσ) (X := X) h hstar d Y (potential Y g m b) := by
  have hc : 0 < (scale n B)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (scale_one n hB))
  refine ⟨_,hc,_,pow_pos hc 4,?_⟩
  intro σ hσ X T Y hY _ g m b d h hstar hd hd' hr hg hm hb hh ht hh' ht' φ
  refine ⟨stable_radius n hB T hY hd hd' hr hg hm hb hh hh' φ,
    (stable_radius n hB T hY hd hd' hr hg hm hb ht ht' φ).trans ?_⟩
  have he : Real.exp (-(d/4) * quarticOn Y φ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (quartic_nonneg Y φ))
  refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) he)).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

end
end ConformalPhi4.BMS
