import ConformalPhi4.BMS.Pointwise
import ConformalPhi4.BMS.Potential
import ConformalPhi4.BMSOrbitQ
import ConformalPhi4.BMSExtractionGeometry
import ConformalPhi4.BMSGaussianSymmetry
import ConformalPhi4.WardTraceFrame

/-! 附录 A，B5(i)。在两个低次 Wick 项中先提出两次距离幂。
三个核的奇性分别为 `7/4`、`5/4`、`11/4`，统一由 L¹ 权重 `nk` 控制。
剩余部分作为 L∞ 值多项式估计混合方向导数，再用 L¹ 配对积分。
取 `R = max (d^(-1/4)) (directionNorm φ)` 时，六次项与 `‖g‖²` 合并为
`d^(1/2)` 量级；在零场可取 `R = H`，保留 `d²`。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace QEstimate

/-! 在半范数球上同时控制从零阶到 `n` 阶的混合方向值，允许向量值函数。 -/
section Jets
variable {V E F G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : Seminorm ℝ V} {x : V} {h A B : ℝ} {n : ℕ} {f : V → E} {g : V → F}

structure Jets (q : Seminorm ℝ V) (x : V) (h : ℝ) (n : ℕ) (A : ℝ) (f : V → E) : Prop where
  nn : 0 ≤ A
  smooth : ContDiff ℝ n f
  bound : ∀ j ≤ n, ∀ v : Fin j → V, (∀ i, q (v i) ≤ h) →
    ‖iteratedFDeriv ℝ j f x v‖ ≤ A

lemma Jets.mono (hf : Jets q x h n A f) (hle : A ≤ B) : Jets q x h n B f :=
  ⟨hf.nn.trans hle,hf.smooth,fun j hj v hv => (hf.bound j hj v hv).trans hle⟩

lemma Jets.lower (hf : Jets q x h (n+1) A f) : Jets q x h n A f :=
  ⟨hf.nn,hf.smooth.of_le (by simp),fun j hj => hf.bound j (by omega)⟩

lemma Jets.post (hf : Jets q x h n A f) (T : E →L[ℝ] F) (hB : 0 ≤ B)
    (ht : ∀ y, ‖T y‖ ≤ B * ‖y‖) : Jets q x h n (B*A) (T ∘ f) := by
  refine ⟨mul_nonneg hB hf.nn,T.contDiff.comp hf.smooth,fun j hj v hv => ?_⟩
  rw [T.iteratedFDeriv_comp_left hf.smooth.contDiffAt (by exact_mod_cast hj)]
  exact (ht _).trans (mul_le_mul_of_nonneg_left (hf.bound j hj v hv) hB)

lemma Jets.const (e : E) (he : ‖e‖ ≤ A) : Jets q x h n A (fun _ => e) := by
  have hA := (norm_nonneg e).trans he
  refine ⟨hA,contDiff_const,fun j _ v _ => ?_⟩
  cases j with
  | zero => simpa only [iteratedFDeriv_zero_apply] using he
  | succ j => simp [iteratedFDeriv_succ_const,hA]

lemma Jets.linear (T : V →L[ℝ] E) (he : ‖T x‖ ≤ A) (hv : ∀ v, q v ≤ h → ‖T v‖ ≤ A) :
    Jets q x h n A T := by
  have hA := (norm_nonneg _).trans he
  refine ⟨hA,T.contDiff,fun j _ v hm => ?_⟩
  match j with
  | 0 => simpa only [iteratedFDeriv_zero_apply] using he
  | 1 =>
    rw [iteratedFDeriv_one_apply,T.fderiv]
    exact hv _ (hm 0)
  | j+2 =>
    rw [iteratedFDeriv_succ_apply_right]
    simp only [ContinuousLinearMap.fderiv,iteratedFDeriv_succ_const,Pi.zero_apply]
    exact (norm_zero : ‖(0:E)‖ = 0).trans_le hA

def slot (f : V → E) (v : V) (y : V) := fderiv ℝ f y v

lemma slot_eq (hf : ContDiff ℝ (n+1:ℕ) f) (v x : V) {j : ℕ} (hj : j ≤ n) (m : Fin j → V) :
    iteratedFDeriv ℝ j (slot f v) x m =
      iteratedFDeriv ℝ (j+1) f x (Fin.snoc (α := fun _ => V) m v) := by
  let T := ContinuousLinearMap.apply ℝ E v
  change iteratedFDeriv ℝ j (T ∘ fderiv ℝ f) x m = _
  have hd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [T.iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast hj),
    iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  rfl

lemma Jets.slot_bound (hf : Jets q x h (n+1) A f) {v : V} (hv : q v ≤ h) :
    Jets q x h n A (slot f v) := by
  refine ⟨hf.nn,(hf.smooth.fderiv_right (by simp : (n : WithTop ℕ∞)+1 ≤ _)).clm_apply
    contDiff_const,fun j hj m hm => ?_⟩
  rw [slot_eq hf.smooth v x hj]
  apply hf.bound _ (by omega)
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  exact ⟨hm,hv⟩

lemma Jets.add {g : V → E} (hf : Jets q x h n A f) (hg : Jets q x h n B g) :
    Jets q x h n (A+B) (fun y => f y + g y) := by
  refine ⟨add_nonneg hf.nn hg.nn,hf.smooth.add hg.smooth,fun j hj v hv => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (hf.smooth.of_le (by exact_mod_cast hj)).contDiffAt
    (hg.smooth.of_le (by exact_mod_cast hj)).contDiffAt,add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound _ hj v hv) (hg.bound _ hj v hv))

lemma Jets.sub {g : V → E} (hf : Jets q x h n A f) (hg : Jets q x h n B g) :
    Jets q x h n (A+B) (fun y => f y - g y) := by
  refine ⟨add_nonneg hf.nn hg.nn,hf.smooth.sub hg.smooth,fun j hj v hv => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply (hf.smooth.of_le (by exact_mod_cast hj)).contDiffAt
    (hg.smooth.of_le (by exact_mod_cast hj)).contDiffAt,sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound _ hj v hv) (hg.bound _ hj v hv))

lemma Jets.eval (hf : Jets q x h n A f) : ‖f x‖ ≤ A := by
  simpa only [iteratedFDeriv_zero_apply] using
    hf.bound 0 (Nat.zero_le _) (fun _ => 0) (fun i => i.elim0)

lemma Jets.bilinear (T : E →L[ℝ] F →L[ℝ] G) (ht : ∀ u v, ‖T u v‖ ≤ ‖u‖ * ‖v‖)
    (hf : Jets q x h n A f) (hg : Jets q x h n B g) :
    Jets q x h n (2^n * (A*B)) (fun y => T (f y) (g y)) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨mul_nonneg (by positivity) (mul_nonneg hf.nn hg.nn),
      (T.contDiff.comp hf.smooth).clm_apply hg.smooth,fun j hj v hv => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [iteratedFDeriv_zero_apply,pow_zero,one_mul]
    exact (ht _ _).trans (mul_le_mul hf.eval hg.eval (norm_nonneg _) hf.nn)
  | succ n ih =>
    have hn := mul_nonneg hf.nn hg.nn
    have hc : ContDiff ℝ (n+1:ℕ) (fun y => T (f y) (g y)) :=
      (T.contDiff.comp hf.smooth).clm_apply hg.smooth
    refine ⟨by positivity,hc,fun j hj v hv => ?_⟩
    cases j
    · have zer := (ht _ _).trans (mul_le_mul hf.eval hg.eval (norm_nonneg _) hf.nn)
      rw [iteratedFDeriv_zero_apply]
      exact zer.trans (le_mul_of_one_le_left hn (one_le_pow₀ one_le_two))
    rename_i j
    let w := v (Fin.last j)
    have hw : q w ≤ h := hv _
    have he : slot (fun y => T (f y) (g y)) w =
        fun y => T (f y) (slot g w y) + T (slot f w y) (g y) := by
      funext y
      have hf' := (hf.smooth.differentiable (by simp) y).hasFDerivAt
      have hg' := (hg.smooth.differentiable (by simp) y).hasFDerivAt
      unfold slot
      exact congrArg (fun D : V →L[ℝ] G => D w) ((T.hasFDerivAt.comp y hf').clm_apply hg').fderiv
    have hd := (ih hf.lower (hg.slot_bound hw)).add (ih (hf.slot_bound hw) hg.lower)
    rw [← he] at hd
    have hv' (k) : q (Fin.init v k) ≤ h := hv k.castSucc
    have hs := hd.bound j (by omega) (Fin.init v) hv'
    rw [slot_eq hc w x (by omega), show w = v (Fin.last j) from rfl,Fin.snoc_init_self] at hs
    exact hs.trans_eq (by ring)

lemma eval_deriv {j : ℕ} {f : V → ℂ} (x u : V) (v : Fin j → V)
    (hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x) :
    fderiv ℝ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℂ v ∘
      iteratedFDeriv ℝ j f) x u =
      iteratedFDeriv ℝ (j+1) f x (Fin.cons u v) := by
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℂ v
  rw [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  exact congrArg (fun D : V →L[ℝ] ℂ => D u) (T.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

end Jets

/-! `A` 只承担数值系数、协方差和乘法的代价；`R` 承担场值和方向。
单独记录这两者的幂，以保证 `R` 的最高次数恰为六。 -/
section Polynomial
variable {Ω V : Type} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Scale (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  q : Seminorm ℝ V
  x : V
  h : ℝ
  n : ℕ
  A : ℝ
  R : ℝ
  two : 2 ≤ A
  pow : 2^n ≤ A
  one : 1 ≤ R
  size : q x ≤ R
  radius : h ≤ R

variable {μ : Measure Ω} {s : Scale V} {a b k l : ℕ} {f g : V → Ω → ℂ}

def Poly (μ : Measure Ω) (s : Scale V) (a k : ℕ) (f : V → Ω → ℂ) : Prop :=
  ∃ F : V → Lp ℂ ∞ μ, (∀ v, (F v : Ω → ℂ) =ᵐ[μ] f v) ∧
    Jets s.q s.x s.h s.n (s.A^a * s.R^k) F

lemma Poly.mono (hf : Poly μ s a k f) (ha : a ≤ b) (hk : k ≤ l) : Poly μ s b l f := by
  obtain ⟨F,hF,h⟩ := hf
  have hA := one_le_two.trans s.two
  exact ⟨F,hF,h.mono (mul_le_mul (pow_le_pow_right₀ hA ha) (pow_le_pow_right₀ s.one hk)
    (pow_nonneg (zero_le_one.trans s.one) _) (pow_nonneg (zero_le_one.trans hA) _))⟩

lemma Poly.add (hf : Poly μ s a k f) (hg : Poly μ s b l g) :
    Poly μ s (max a b + 1) (max k l) (fun v z => f v z + g v z) := by
  obtain ⟨F,hF,u⟩ := hf.mono (le_max_left a b) (le_max_left k l)
  obtain ⟨G,hG,v⟩ := hg.mono (le_max_right a b) (le_max_right k l)
  refine ⟨fun x => F x + G x,fun x => (Lp.coeFn_add _ _).trans ((hF x).add (hG x)),
    (u.add v).mono ?_⟩
  rw [← two_mul,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_right s.two u.nn

lemma Poly.sub (hf : Poly μ s a k f) (hg : Poly μ s b l g) :
    Poly μ s (max a b + 1) (max k l) (fun v z => f v z - g v z) := by
  obtain ⟨F,hF,u⟩ := hf.mono (le_max_left a b) (le_max_left k l)
  obtain ⟨G,hG,v⟩ := hg.mono (le_max_right a b) (le_max_right k l)
  refine ⟨fun x => F x - G x,fun x => (Lp.coeFn_sub _ _).trans ((hF x).sub (hG x)),
    (u.sub v).mono ?_⟩
  rw [← two_mul,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_right s.two u.nn

lemma Poly.mul (hf : Poly μ s a k f) (hg : Poly μ s b l g) :
    Poly μ s (a+b+1) (k+l) (fun v z => f v z * g v z) := by
  obtain ⟨F,hF,u⟩ := hf
  obtain ⟨G,hG,v⟩ := hg
  let C := ContinuousLinearMap.mul ℝ ℂ
  let T := C.holderL μ ∞ ∞ ∞
  have ht (m p : Lp ℂ ∞ μ) : ‖T m p‖ ≤ ‖m‖ * ‖p‖ := by
    refine (C.norm_holder_apply_apply_le (r := ∞) m p).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)) (norm_nonneg _)
  refine ⟨fun x => T (F x) (G x),fun x =>
    (C.coeFn_holder (r := ∞) (F x) (G x)).trans ((hF x).mul (hG x)),
    (u.bilinear T ht v).mono ?_⟩
  refine (mul_le_mul_of_nonneg_right s.pow (mul_nonneg u.nn v.nn)).trans_eq ?_
  rw [pow_succ',pow_add,pow_add]
  ring

lemma top_norm {u : Ω → ℂ} (hu : MemLp u ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ z ∂μ, ‖u z‖ ≤ C) : ‖hu.toLp u‖ ≤ C := by
  rw [Lp.norm_toLp,eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound hb)

lemma Poly.fixed {u : Ω → ℂ} (hm : AEStronglyMeasurable u μ) (hb : ∀ᵐ z ∂μ, ‖u z‖ ≤ s.A) :
    Poly μ s 1 0 (fun _ => u) := by
  have hu := memLp_top_of_bound hm _ hb
  refine ⟨fun _ => hu.toLp u,fun _ => hu.coeFn_toLp, Jets.const _ ?_⟩
  rw [pow_one,pow_zero,mul_one]
  exact top_norm hu (zero_le_two.trans s.two) hb

lemma Poly.scalar (c : ℂ) (hc : ‖c‖ ≤ s.A) :
    Poly μ s 1 0 (fun _ _ => c) :=
  Poly.fixed aestronglyMeasurable_const (Eventually.of_forall fun _ => hc)

lemma Poly.pow (hf : Poly μ s a k f) (j : ℕ) :
    Poly μ s (1 + j*(a+1)) (j*k) (fun v z => f v z ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero,zero_mul,add_zero]
    exact Poly.scalar _ (by rw [norm_one]; exact one_le_two.trans s.two)
  | succ j ih =>
    simp only [pow_succ, Nat.succ_mul]
    rw [show 1 + (j * (a+1) + (a+1)) = 1 + j * (a+1) + a + 1 by omega]
    exact ih.mul hf

lemma Poly.linear (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, s.q v ≤ C * ‖v‖)
    (hm : ∀ v, AEStronglyMeasurable (f v) μ)
    (ha : ∀ u v, f (u+v) =ᵐ[μ] f u + f v)
    (hs : ∀ (c : ℝ) v, f (c • v) =ᵐ[μ] c • f v)
    (hb : ∀ v, ∀ᵐ z ∂μ, ‖f v z‖ ≤ s.A * s.q v) : Poly μ s 1 1 f := by
  obtain ⟨C,hC,h⟩ := hT
  have hl (v : V) := memLp_top_of_bound (hm v) _ (hb v)
  let F : V →ₗ[ℝ] Lp ℂ ∞ μ :=
    { toFun v := (hl v).toLp (f v)
      map_add' u v := by
        apply Lp.ext
        exact ((hl _).coeFn_toLp.trans (ha _ _)).trans
          ((((hl u).coeFn_toLp.add (hl v).coeFn_toLp).symm).trans (Lp.coeFn_add _ _).symm)
      map_smul' c v := by
        apply Lp.ext
        exact ((hl _).coeFn_toLp.trans (hs c v)).trans
          ((((hl v).coeFn_toLp.const_smul c).symm).trans (Lp.coeFn_smul _ _).symm) }
  have hA := zero_le_two.trans s.two
  have hF (v : V) : ‖F v‖ ≤ s.A * s.q v :=
    top_norm (hl v) (mul_nonneg hA (apply_nonneg _ _)) (hb v)
  let T := F.mkContinuous (s.A*C) fun v =>
    (hF v).trans ((mul_le_mul_of_nonneg_left (h v) hA).trans_eq (mul_assoc ..).symm)
  refine ⟨T,fun v => (hl v).coeFn_toLp,?_⟩
  rw [pow_one,pow_one]
  exact Jets.linear T ((hF _).trans (mul_le_mul_of_nonneg_left s.size hA))
    fun v hv => (hF v).trans (mul_le_mul_of_nonneg_left (hv.trans s.radius) hA)

lemma ae_top (u : Lp ℂ ∞ μ) : ∀ᵐ z ∂μ, ‖u z‖ ≤ ‖u‖ := by
  simpa only [Lp.norm_def,lpNorm,if_pos (Lp.aestronglyMeasurable u)] using
    ae_le_lpNorm_exponent_top (Lp.memLp u)

lemma Poly.integrate (hf : Poly μ s a k f) {w : Ω → ℂ} (hw : Integrable w μ) :
    Jets s.q s.x s.h s.n ((∫ z, ‖w z‖ ∂μ) * (s.A^a * s.R^k))
      (fun v => ∫ z, w z * f v z ∂μ) := by
  obtain ⟨F,hF,h⟩ := hf
  let C := ContinuousLinearMap.mul ℝ ℂ
  let T := C.lpPairing μ 1 ∞ (hw.toL1 w)
  have he (u : Lp ℂ ∞ μ) : T u = ∫ z, w z * u z ∂μ := by
    rw [show T = C.lpPairing μ 1 ∞ (hw.toL1 w) from rfl,C.lpPairing_eq_integral]
    exact integral_congr_ae (hw.coeFn_toL1.mul (EventuallyEq.rfl : u =ᵐ[μ] u))
  have he' : (fun v => ∫ z, w z * f v z ∂μ) = T ∘ F := by
    funext v
    rw [Function.comp_apply,he]
    exact integral_congr_ae (EventuallyEq.rfl.mul (hF v).symm)
  rw [he']
  refine h.post T (integral_nonneg fun _ => norm_nonneg _) fun u => ?_
  rw [he,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.norm.mul_const _) ?_
  filter_upwards [ae_top u] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

end Polynomial

/-! 差变量的三个核。`‖·‖` 为上确界范数，`euclideanLength` 才是核权重所用的长度。 -/

abbrev Pair := E3 × E3
def delta (z : Pair) := z.1 - z.2
def mult (p : Fin 3) : ℕ := if p = 0 then 0 else 2
def kernel (w : WeightedKernels) (p : Fin 3) (y : E3) : ℂ :=
  w.rep p (WithLp.toLp 2 y) * (‖y‖:ℂ) ^ mult p / (nk y:ℂ)

lemma delta_meas : Measurable delta := measurable_fst.sub measurable_snd

lemma kernel_meas (w : WeightedKernels) (p : Fin 3) : Measurable (kernel w p) := by
  have hm : Measurable (w.rep p) := by
    apply Measurable.indicator _ Metric.isOpen_ball.measurableSet
    exact ((measurable_norm.pow_const (kernelExponent p)).inv).smul
      (Lp.stronglyMeasurable (w.data p)).measurable
  exact ((hm.comp (PiLp.volume_preserving_toLp (ι := Fin 3)).measurable).mul
    ((Complex.measurable_ofReal.comp measurable_norm).pow_const _)).div
    (Complex.measurable_ofReal.comp nk_meas)

lemma norm_le_euc (y : E3) : ‖y‖ ≤ euclideanLength y :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    PiLp.norm_apply_le (WithLp.toLp 2 y : R3) i

variable {w : WeightedKernels} {B : ℝ} {D : Sm}

lemma kernel_le (hB : 0 ≤ B) (hw : w.kernelNorm ≤ B) (p : Fin 3) :
    ∀ᵐ z : Pair, ‖kernel w p (delta z)‖ ≤ B := by
  have hs : Measure.QuasiMeasurePreserving delta volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hs
  filter_upwards [ae_ne,he.ae (w.weight_rep p),he.ae (ae_top (w.data p))] with z hz hk ha
  let y := delta z
  have h₀ : ∀ j, y j ≠ 0 := hz
  by_cases hy : 1 ≤ ‖y‖
  · rw [kernel,w.rep_support p (hy.trans (norm_le_euc y)),zero_mul,zero_div,norm_zero]
    exact hB
  have ht : 0 < ‖y‖ := norm_pos_iff.mpr fun e => h₀ 0 (by rw [e]; rfl)
  have hp : kernelExponent p - mult p ≤ 11 / 4 := by fin_cases p <;> norm_num [kernelExponent,mult]
  let u := w.rep p (WithLp.toLp 2 y)
  have hx : ‖euclideanLength y ^ kernelExponent p • u‖ ≤ B :=
    (congrArg norm hk).trans_le (ha.trans ((w.norm_data_le p).trans hw))
  rw [norm_smul,Real.norm_of_nonneg (by unfold euclideanLength; positivity)] at hx
  have hu : ‖u‖ ≤ B * ‖y‖ ^ (-kernelExponent p) := by
    rw [Real.rpow_neg ht.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos ht _),mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.le (norm_le_euc y) (by unfold kernelExponent; positivity))
      (norm_nonneg _)).trans hx
  change ‖u * (‖y‖:ℂ)^mult p / (nk y:ℂ)‖ ≤ B
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (nk_nonneg _),
    div_le_iff₀ (nk_pos h₀ (lt_of_not_ge hy))]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ‖y‖^mult p)).trans ?_
  rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add ht,
    show -kernelExponent p + (mult p : ℝ) = -(kernelExponent p - mult p) by ring]
  exact mul_le_mul_of_nonneg_left (le_nk h₀ (lt_of_not_ge hy) hp) hB

def CovBound (B : ℝ) (D : Sm) : Prop :=
  ∀ a ∈ mi 2, ∀ x, euclideanLength x ≤ 1 → |(pa a D : E3 → ℝ) x| ≤ B
def EvenCov (D : Sm) : Prop :=
  ∀ j x, (D : E3 → ℝ) (reflectE j x) = (D : E3 → ℝ) x

lemma CovBound.value (hc : CovBound B D) {y : E3} (hy : euclideanLength y ≤ 1) :
    |(D : E3 → ℝ) y| ≤ B := by
  simpa only [pa_zero] using hc 0 (zeroIndex 2).property y hy

lemma CovBound.origin (hc : CovBound B D) : |(D : E3 → ℝ) 0| ≤ B :=
  hc.value (by simp [euclideanLength])

lemma EvenCov.origin (he : EvenCov D) (j : Fin 3) : (pd j D : E3 → ℝ) 0 = 0 := by
  have h : reflectSmooth j D = D := Subtype.ext (funext (he j))
  have ht := pd_reflectSmooth j j D
  rw [h,if_pos rfl] at ht
  have hx : reflectE j 0 = 0 := by ext i; simp
  have hv := congrArg (fun f : Sm => (f : E3 → ℝ) 0) ht
  change (pd j D : E3 → ℝ) 0 = -1 * (pd j D : E3 → ℝ) (reflectE j 0) at hv
  rw [hx] at hv
  linarith

lemma CovBound.diff (hc : CovBound B D) (he : EvenCov D) {y : E3} (hy : euclideanLength y ≤ 1) :
    |(D : E3 → ℝ) 0 - (D : E3 → ℝ) y| ≤ 9 * B * ‖y‖^2 := by
  have hB := (abs_nonneg _).trans hc.origin
  have hs (u : E3) (hu : u ∈ segment ℝ (0:E3) y) :
      euclideanLength u ≤ 1 ∧ ‖u‖ ≤ ‖y‖ := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hu
    have hb' : b ≤ 1 := by linarith
    rw [smul_zero,zero_add,norm_smul,Real.norm_of_nonneg hb]
    have eq : (WithLp.toLp 2 (b • y) : R3) = b • WithLp.toLp 2 y := rfl
    unfold euclideanLength
    rw [eq,norm_smul,Real.norm_of_nonneg hb]
    exact ⟨mul_le_one₀ hb' (norm_nonneg _) hy,mul_le_of_le_one_left (norm_nonneg _) hb'⟩
  have h₀ := left_mem_segment ℝ (0:E3) y
  have hp (u : E3) (hu : u ∈ segment ℝ (0:E3) y) (j : Fin 3) :
      |(pd j D : E3 → ℝ) u| ≤ 3 * B * ‖y‖ := by
    have h₂ (v : E3) (hv : v ∈ segment ℝ (0:E3) y) (i : Fin 3) :=
      hc _ (Spatial.second i j).property v (hs _ hv).1
    simp only [Spatial.pa_second] at h₂
    have hg := grad_lip (convex_segment _ _) (pd j D) hB h₂ hu h₀
    rw [he.origin,sub_zero,sub_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (hs u hu).2 (by positivity))
  have hg := grad_lip (convex_segment _ _) D (by positivity) hp h₀ (right_mem_segment _ _ _)
  rw [zero_sub,norm_neg] at hg
  exact hg.trans_eq (by ring)

def trunc (f : E3 → ℝ) : Pair → ℂ :=
  {z | euclideanLength (delta z) ≤ 1}.indicator fun z => (f (delta z) : ℂ)

def covRatio (D : Sm) (y : E3) := ((D : E3 → ℝ) 0 - (D : E3 → ℝ) y) / ‖y‖^2

lemma trunc_poly {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Scale V}
    {μ : Measure Pair} {f : E3 → ℝ} (hm : Measurable f)
    (hb : ∀ y, euclideanLength y ≤ 1 → |f y| ≤ s.A) :
    Poly μ s 1 0 (fun _ => trunc f) := by
  have he : Measurable (fun z => euclideanLength (delta z)) :=
    ((PiLp.volume_preserving_toLp (ι := Fin 3)).measurable.comp delta_meas).norm
  refine Poly.fixed ((Complex.measurable_ofReal.comp (hm.comp delta_meas)).indicator
    (measurableSet_le he measurable_const)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases h : z ∈ {z | euclideanLength (delta z) ≤ 1}
  · rw [trunc,Set.indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs]
    exact hb _ h
  · rw [trunc,Set.indicator_of_notMem h,norm_zero]
    exact zero_le_two.trans s.two

lemma ratio_le (hc : CovBound B D) (he : EvenCov D) (y : E3) (hy : euclideanLength y ≤ 1) :
    |covRatio D y| ≤ 9 * B := by
  have hB := (abs_nonneg _).trans hc.origin
  by_cases hz : y = 0
  · simp only [hz,covRatio,sub_self,zero_div,abs_zero]
    positivity
  rw [covRatio,abs_div,abs_of_nonneg (sq_nonneg ‖y‖),div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)]
  exact hc.diff he hy

/-! 两个点值和差商都是从场到 L∞ 的有界线性映射。
接触包括公共棱和顶点，分母用两点的上确界距离。 -/
variable {σ L i n : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {h : ℝ} {g m : ℂ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X
local notation "μX" => Measure.restrict (volume : Measure Pair) (tX X)

lemma trace_bound (hs : 4 ≤ σ) : TraceBound σ hσ X := by
  obtain ⟨K,hK,h⟩ := pointwise_fluctuation_bound 1 σ hs
  apply traceBound_of_B2 (κ := 1) (α := 1) zero_le_one zero_le_one hK.le
  intro φ
  simpa using h one_pos le_rfl φ 1 le_rfl

def read (u : Pair → E3) (φ : V) (z : Pair) : ℂ := fieldValue φ (u z)
def slope (φ : V) (z : Pair) : ℂ := (read Prod.fst φ z - read Prod.snd φ z) / (‖delta z‖:ℂ)

lemma inside (hp : IsPoly L i X) (x : X) {u : E3} (hu : u ∈ cb x.val) (φ : V) :
    fieldValue φ u = fieldTrace φ x (zeroIndex 2) u := by
  rw [fieldValue,sum_eq_single_of_mem x (mem_univ _),Set.indicator_of_mem hu]
  intro b _ hn
  exact Set.indicator_of_notMem (fun hb => Set.disjoint_left.mp
    (FSp.cb_disj hp.2 b.property x.property (fun h => hn (Subtype.ext h))) hb hu) _

lemma read_add (u : Pair → E3) (φ ψ : V) (z : Pair) :
    read u (φ+ψ) z = read u φ z + read u ψ z := by
  unfold read fieldValue
  rw [← Complex.ofReal_add,← Finset.sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : u z ∈ cb x.val
  · simp only [Set.indicator_of_mem hx,trace_sum φ ψ _ _ (cb_sub_cube hx)]
  · simp [hx]

lemma read_smul (u : Pair → E3) (c : ℝ) (φ : V) (z : Pair) :
    read u (c • φ) z = c • read u φ z := by
  unfold read fieldValue
  rw [Complex.real_smul,← Complex.ofReal_mul,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : u z ∈ cb x.val
  · simp only [Set.indicator_of_mem hx,trace_scale c φ _ _ (cb_sub_cube hx)]
  · simp [hx]

lemma read_meas (T : TraceBound σ hσ X) {u : Pair → E3} (hu : Continuous u) (φ : V) :
    AEStronglyMeasurable (read u φ) μX := by
  obtain ⟨F,_,hF⟩ := T.pair_value u hu
  exact (Lp.aestronglyMeasurable (F φ)).congr (hF φ)

lemma slope_le (hL : 0 < L) (hp : IsPoly L i X) {z : Pair} (hz : z ∈ tX X) (φ : V) :
    ‖slope φ z‖ ≤ 6 * q φ := by
  obtain ⟨a,ha,b,hb,hu,hv,hs⟩ := hz
  have ht := FSp.tch_pair hL hp.1 ha hb hs
  have ea : a = ⟨i,a.pos⟩ := Blk.ext (hp.2 _ ha) rfl
  have eb : b = ⟨i,b.pos⟩ := Blk.ext (hp.2 _ hb) rfl
  rw [ea,eb] at ht
  obtain ⟨r,⟨hra,hrb⟩,h₁,h₂⟩ :=
    mid_pt ((tch_same hL _ _ _).mp ht) (cb_sub_cube hu) (cb_sub_cube hv)
  let x : X := ⟨a,ha⟩
  let y : X := ⟨b,hb⟩
  have he := (fieldHasTraces φ).2 x y (zeroIndex 2) r hra hrb
  have h₃ := Spatial.value_lip φ x (cb_sub_cube hu) hra
  rw [he] at h₃
  have h₄ := Spatial.value_lip φ y hrb (cb_sub_cube hv)
  have hn := apply_nonneg q φ
  have hq : 0 ≤ 3 * q φ := by positivity
  rw [slope,read,read,inside hp x hu,inside hp y hv,norm_div,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg (norm_nonneg _)]
  rcases (norm_nonneg (delta z)).eq_or_lt with h0 | ht'
  · rw [← h0,div_zero]; positivity
  rw [div_le_iff₀ ht']
  exact (abs_sub_le _ _ _).trans ((add_le_add (h₃.trans (mul_le_mul_of_nonneg_left h₁ hq))
    (h₄.trans (mul_le_mul_of_nonneg_left h₂ hq))).trans_eq (by unfold delta; ring))

lemma inputs (T : TraceBound σ hσ X) (hL : 0 < L) (hp : IsPoly L i X)
    {s : Scale V} (hs : s.q = q) (ha : 6 ≤ s.A) :
    Poly μX s 1 1 (read Prod.fst) ∧ Poly μX s 1 1 (read Prod.snd) ∧ Poly μX s 1 1 slope := by
  have hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, s.q v ≤ C * ‖v‖ := by rw [hs]; exact T
  have hr (u : Pair → E3) (hu : Continuous u)
      (hc : ∀ z ∈ tX X, ∃ x : X, u z ∈ cb x.val) : Poly μX s 1 1 (read u) := by
    refine Poly.linear hT (read_meas T hu)
      (fun φ ψ => Eventually.of_forall (read_add u φ ψ))
      (fun c φ => Eventually.of_forall (read_smul u c φ)) ?_
    intro φ
    filter_upwards [ae_restrict_mem (tX_meas X)] with z hz
    obtain ⟨x,hx⟩ := hc z hz
    rw [read,inside hp x hx,Complex.norm_real,Real.norm_eq_abs,hs]
    exact (trace_le_direction φ x _ (cb_sub_cube hx)).trans
      (le_mul_of_one_le_left (apply_nonneg _ _) (one_le_two.trans s.two))
  refine ⟨hr _ continuous_fst ?_,hr _ continuous_snd ?_,Poly.linear hT ?_ ?_ ?_ ?_⟩
  · rintro z ⟨x,hx,_,_,hz,_⟩; exact ⟨⟨x,hx⟩,hz⟩
  · rintro z ⟨_,_,y,hy,_,hz,_⟩; exact ⟨⟨y,hy⟩,hz⟩
  · intro φ
    exact (((read_meas T continuous_fst φ).aemeasurable.sub
      (read_meas T continuous_snd φ).aemeasurable).div
      (Complex.measurable_ofReal.comp delta_meas.norm).aemeasurable).aestronglyMeasurable
  · intro φ ψ
    refine Eventually.of_forall fun z => ?_
    simp only [slope,read_add,Pi.add_apply]
    ring
  · intro c φ
    refine Eventually.of_forall fun z => ?_
    simp only [slope,read_smul,Pi.smul_apply,Complex.real_smul]
    ring
  · intro φ
    filter_upwards [ae_restrict_mem (tX_meas X)] with z hz
    rw [hs]
    exact (slope_le hL hp hz φ).trans (mul_le_mul_of_nonneg_right ha (apply_nonneg _ _))

/-! 三个 Wick 多项式的有界部分。低两项中 `t` 是场差商，`e` 是协方差二阶差商。 -/

def cubicPair (u v c r : ℂ) :=
  u^3 * v^3 - 3*c*(u*v^3+u^3*v) + 9*c^2*u*v - 9*r*u^2*v^2 +
    9*c*r*(u^2+v^2) - 9*c^2*r + 18*r^2*u*v - 6*r^3

def quadraticPair (u v t c r e : ℂ) :=
  t^2 * (u+v)^2 - 4*c*t^2 - 8*e*u*v + 4*e*(c+r)

def linearPair (t e : ℂ) := t^2 - 2*e

def wick (D : Sm) (w : WeightedKernels) (φ : V) (z : Pair) : ℂ :=
  let u := read Prod.fst φ z
  let v := read Prod.snd φ z
  let t := slope φ z
  let c := ((D : E3 → ℝ) 0 : ℂ)
  let r := trunc (D : E3 → ℝ) z
  let e := trunc (covRatio D) z
  8 * kernel w 0 (delta z) * cubicPair u v c r -
    18 * kernel w 1 (delta z) * quadraticPair u v t c r e -
    24 * kernel w 2 (delta z) * linearPair t e

lemma wick_poly (T : TraceBound σ hσ X) (hL : 0 < L) (hp : IsPoly L i X) (hB : 1 ≤ B)
    (hw : w.kernelNorm ≤ B) (hc : CovBound B D) (he : EvenCov D)
    {s : Scale V} (hs : s.q = q) (ha : 24 * B ≤ s.A) :
    Poly μX s 100 6 (wick D w) := by
  obtain ⟨U,V',Z⟩ := inputs T hL hp hs (by linarith)
  have C := Poly.scalar (μ := μX) (s := s) ((D : E3 → ℝ) 0 : ℂ) (by
    rw [Complex.norm_real,Real.norm_eq_abs]; linarith [hc.origin])
  have R := trunc_poly (μ := μX) (s := s) (sm_cont D).measurable
    (fun y hy => (hc.value hy).trans (by linarith))
  have E := trunc_poly (μ := μX) (s := s) (f := covRatio D)
    ((measurable_const.sub (sm_cont D).measurable).div (measurable_norm.pow_const _))
    (fun y hy => (ratio_le hc he y hy).trans (by linarith))
  have K (p) : Poly μX s 1 0 (fun _ z => kernel w p (delta z)) :=
    Poly.fixed ((kernel_meas w p).comp delta_meas).aestronglyMeasurable
      (ae_restrict_of_ae ((kernel_le (by linarith) hw p).mono fun _ h => h.trans (by linarith)))
  have num (a : ℂ) (ha' : ‖a‖ ≤ 24) := Poly.scalar (μ := μX) (s := s) a (ha'.trans (by linarith))
  have a₂ := num 2 (by norm_num)
  have a₃ := num 3 (by norm_num)
  have a₄ := num 4 (by norm_num)
  have a₆ := num 6 (by norm_num)
  have a₈ := num 8 (by norm_num)
  have a₉ := num 9 (by norm_num)
  have a₁₈ := num 18 (by norm_num)
  have a₂₄ := num 24 (by norm_num)
  have p₀ := (U.pow 3).mul (V'.pow 3)
  have p₁ := (a₃.mul C).mul ((U.mul (V'.pow 3)).add ((U.pow 3).mul V'))
  have p₂ := ((a₉.mul (C.pow 2)).mul U).mul V'
  have p₃ := ((a₉.mul R).mul (U.pow 2)).mul (V'.pow 2)
  have p₄ := ((a₉.mul C).mul R).mul ((U.pow 2).add (V'.pow 2))
  have p₅ := (a₉.mul (C.pow 2)).mul R
  have p₆ := ((a₁₈.mul (R.pow 2)).mul U).mul V'
  have p₇ := a₆.mul (R.pow 3)
  have P := (((((((p₀.sub p₁).add p₂).sub p₃).add p₄).sub p₅).add p₆).sub p₇)
  have b₀ := (Z.pow 2).mul ((U.add V').pow 2)
  have b₁ := (a₄.mul C).mul (Z.pow 2)
  have b₂ := ((a₈.mul E).mul U).mul V'
  have b₃ := (a₄.mul E).mul (C.add R)
  have Q := ((b₀.sub b₁).sub b₂).add b₃
  have W := (Z.pow 2).sub (a₂.mul E)
  have H := (((a₈.mul (K 0)).mul P).sub ((a₁₈.mul (K 1)).mul Q)).sub ((a₂₄.mul (K 2)).mul W)
  exact H.mono (by decide) (by decide)

lemma cancellations (u v c r : ℝ) {t : ℝ} (ht : 0 < t) :
    (W33 u v c r : ℂ) = cubicPair u v c r ∧
    (W22 u v c r : ℂ) = (t:ℂ)^2 * quadraticPair u v
      (((u:ℂ)-v)/t) c r (((c-r)/t^2:ℝ):ℂ) ∧
    (W11 u v c r : ℂ) = (t:ℂ)^2 * linearPair (((u:ℂ)-v)/t) (((c-r)/t^2:ℝ):ℂ) := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold W33 W22 W11 cubicPair quadraticPair linearPair
  push_cast
  refine ⟨rfl,?_,?_⟩ <;> field_simp <;> ring

def weight (g : ℂ) (z : Pair) : ℂ := g^2 * (nk (delta z) : ℂ)

lemma q_integral (hp : IsPoly L i X) (g : ℂ) (D : Sm) (w : WeightedKernels) :
    localQ (hσ := hσ) (X := X) L i g D w =
      fun φ => ∫ z in tX X, weight g z * wick D w φ z := by
  funext φ
  rw [localQ,if_pos hp,← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_ne] with z hz
  let y := delta z
  have h₀ : ∀ j, y j ≠ 0 := hz
  have ht : 0 < ‖y‖ := norm_pos_iff.mpr fun e => h₀ 0 (by rw [e]; rfl)
  let r : R3 := WithLp.toLp 2 y
  let u := fieldValue φ z.1
  let v := fieldValue φ z.2
  let c := (D : E3 → ℝ) 0
  let d := (D : E3 → ℝ) y
  change g^2 * (8 * w.rep 0 r * (W33 u v c d : ℂ) - 18 * w.rep 1 r * (W22 u v c d : ℂ) -
    24 * w.rep 2 r * (W11 u v c d : ℂ)) = _
  by_cases hr : euclideanLength y < 1
  · have hn : (nk y : ℂ) ≠ 0 := by
      exact_mod_cast (nk_pos h₀ ((norm_le_euc y).trans_lt hr)).ne'
    have hm : z ∈ {z | euclideanLength (delta z) ≤ 1} := hr.le
    obtain ⟨h₃,h₂,h₁⟩ := cancellations u v c d ht
    rw [h₃,h₂,h₁]
    simp only [weight,wick,trunc,Set.indicator_of_mem hm,kernel,
      show mult 0 = 0 from rfl,show mult 1 = 2 from rfl,show mult 2 = 2 from rfl,pow_zero,mul_one]
    unfold slope covRatio read
    dsimp only [u,v,c,d,r,y] at *
    field_simp
  · have hzero (p) : w.rep p (WithLp.toLp 2 (delta z)) = 0 := w.rep_support p (le_of_not_gt hr)
    simp only [wick,kernel,r,y,hzero,mul_zero,zero_mul,zero_div,sub_zero]

lemma weight_int (g : ℂ) (X : Finset Blk) :
    Integrable (weight g) (volume.restrict (tX X)) :=
  (kern_int X).ofReal.const_mul _

lemma weight_le (hn : X.card ≤ 2) (g : ℂ) :
    (∫ z in tX X, ‖weight g z‖) ≤ ‖g‖^2 * (2 * Nk) := by
  simp only [weight,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (nk_nonneg _)]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((kern_bd X).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) Nk_nonneg)) (sq_nonneg _)

def base (n : ℕ) (B : ℝ) := 24 * B + 2^n
def price (n : ℕ) (B : ℝ) := (2 * Nk + 1) * (base n B)^100

lemma price_pos (n : ℕ) (hB : 1 ≤ B) : 0 < price n B := by
  have hb := zero_lt_one.trans_le hB
  have := Nk_nonneg
  unfold price base
  positivity

lemma local_jets (n : ℕ) (T : TraceBound σ hσ X) (hL : 0 < L) (hp : IsPoly L i X)
    (hn : X.card ≤ 2) (hB : 1 ≤ B) (hw : w.kernelNorm ≤ B)
    (hc : CovBound B D) (he : EvenCov D) (φ : V) (g : ℂ)
    {R : ℝ} (hr : 1 ≤ R) (hh : h ≤ R) (hφ : q φ ≤ R) :
    Jets q φ h n (price n B * ‖g‖^2 * R^6) (localQ L i g D w) := by
  have ha : 24 * B ≤ base n B := le_add_of_nonneg_right (by positivity)
  have ha' : 2^n ≤ base n B := le_add_of_nonneg_left (by linarith)
  let s : Scale V := ⟨q,φ,h,n,base n B,R,by linarith,ha',hr,hφ,hh⟩
  have hp' := wick_poly T hL hp hB hw hc he (s := s) rfl ha
  rw [q_integral hp]
  refine (hp'.integrate (weight_int g X)).mono ?_
  have h₁ : 0 ≤ base n B := by linarith
  have h₂ := zero_le_one.trans hr
  have hw' : (∫ z in tX X, ‖weight g z‖) ≤ ‖g‖^2 * (2 * Nk + 1) :=
    (weight_le hn g).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ (base n B)^100 * R^6)).trans_eq
    (by unfold price; ring)

/-! 从混合方向界到 `Order.fieldJet`。半径可小于一；方向同时缩放，
无需对 `h` 取倒数。 -/

lemma jet_le {φ : V} {f : V → ℂ} {A : ℝ} (hh : 0 ≤ h) (hf : Jets q φ h n A f) :
    Order.fieldJet n h f φ ≤ ENNReal.ofReal ((n+1:ℝ)*A) := by
  calc
    _ ≤ ∑ _ ∈ range (n+1), ENNReal.ofReal A := by
      unfold Order.fieldJet
      refine sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [sharp,ENNReal.mul_iSup]
      refine iSup_le fun v => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hfac : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      refine (mul_le_mul_of_nonneg_right (div_le_self (pow_nonneg hh j) hfac) (norm_nonneg _)).trans ?_
      have hv (k) : q (h • (v k).val) ≤ h := by
        rw [map_smul_eq_mul,Real.norm_of_nonneg hh]
        exact mul_le_of_le_one_right hh (v k).property
      have hb := hf.bound j hj' (fun k => h • (v k).val) hv
      rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => h) (fun k => (v k).val),
        prod_const,card_univ,Fintype.card_fin,norm_smul,Real.norm_of_nonneg (pow_nonneg hh _)] at hb
      exact hb
    _ = _ := by rw [sum_const,card_range,← ENNReal.ofReal_nsmul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma jet_mul {f k : V → ℂ} (hh : 0 ≤ h) (hf : ContDiff ℝ n f) (hk : ContDiff ℝ n k) (φ : V) :
    Order.fieldJet n h (fun ψ => f ψ * k ψ) φ ≤
      Order.fieldJet n h f φ * Order.fieldJet n h k φ := by
  let u := fun j : ℕ => ENNReal.ofReal (h^j / j.factorial) * jetCoeff q f φ j
  let v := fun j : ℕ => ENNReal.ofReal (h^j / j.factorial) * jetCoeff q k φ j
  refine le_trans (b := ∑ j ∈ range (n+1), ∑ l ∈ range (j+1), u l * v (j-l)) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (mul_le_mul_of_nonneg_left (jetCoeff_mul_le (n := j) q (hf.of_le (by exact_mod_cast hj'))
      (hk.of_le (by exact_mod_cast hj')) φ) zero_le).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [← mul_assoc,jetCost_mul (Nat.le_of_lt_succ (mem_range.mp hl)) hh]
    exact mul_mul_mul_comm _ _ _ _
  · rw [sum_range_diag_flip (n+1) (fun i j => u i * v j)]
    unfold Order.fieldJet
    rw [sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))

open private PotentialEstimate.piece PotentialEstimate.minus_potential PotentialEstimate.piece_formula
  from ConformalPhi4.BMS.Potential

lemma exp_smooth (n : ℕ) (T : TraceBound σ hσ X) (g m : ℂ) (c : ℝ) :
    ContDiff ℝ n (fun φ : V => Complex.exp (-potential Set.univ g m c φ)) := by
  apply ContDiff.cexp
  rw [PotentialEstimate.minus_potential]
  exact ContDiff.sum fun x _ =>
    (PotentialEstimate.piece_formula T MeasurableSet.univ g m c x n).1

def weighted (L i : ℕ) (g m : ℂ) (D : Sm) (w : WeightedKernels) (φ : V) :=
  localQ L i g D w φ * Complex.exp (-potential Set.univ g m ((D : E3 → ℝ) 0) φ)

def fee (n : ℕ) (B : ℝ) := (n+1:ℝ) * price n B * 9 * 4

lemma fee_pos (n : ℕ) (hB : 1 ≤ B) : 0 < fee n B := by
  have := price_pos n hB
  unfold fee
  positivity

variable {d κ H K : ℝ}

lemma product_bound (T : TraceBound σ hσ X) (hL : 0 < L) (hp : IsPoly L i X)
    (hn : X.card ≤ 2) (hB : 1 ≤ B) (hw : w.kernelNorm ≤ B)
    (hc : CovBound B D) (he : EvenCov D) (hg : ‖g‖ ≤ 3 * d) (hh : 0 < h)
    (hs : Order.StablePotential n (hσ := hσ) (X := X) h h d (blockRegion X)
      (potential (blockRegion X) g m ((D : E3 → ℝ) 0)))
    (φ : V) {R : ℝ} (hr : 1 ≤ R) (hh' : h ≤ R) (hφ : q φ ≤ R) :
    Order.fieldJet n h (weighted L i g m D w) φ ≤
      ENNReal.ofReal (fee n B * d^2 * R^6 * Real.exp (-(d/4) * quarticOn (blockRegion X) φ)) := by
  have hQ := local_jets n T hL hp hn hB hw hc he φ g hr hh' hφ
  have hV := (hs φ).1
  rw [potential_full] at hV
  refine (jet_mul hh.le hQ.smooth (exp_smooth n T g m ((D : E3 → ℝ) 0)) φ).trans
    ((mul_le_mul (jet_le hh.le hQ) hV zero_le zero_le).trans ?_)
  have hP := price_pos n hB
  have hr₀ := zero_le_one.trans hr
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : positiveBlocks X (blockRegion X) ≤ 2 := (card_filter_le _ _).trans hn
  have hv : (2:ℝ) ^ positiveBlocks X (blockRegion X) ≤ 4 :=
    (pow_le_pow_right₀ one_le_two hcard).trans_eq (by norm_num)
  calc
    _ ≤ (n+1:ℝ) * (price n B * (3*d)^2 * R^6) *
        (4 * Real.exp (-(d/4) * quarticOn (blockRegion X) φ)) := by gcongr
    _ = _ := by unfold fee; ring

lemma radius_le (hd : 0 < d) (hh' : d * h^4 ≤ 1) :
    h ≤ d ^ (-(1/4:ℝ)) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast hd.le,show -(1/4:ℝ) * (↑(4:ℕ)) = -1 by norm_num,
    Real.rpow_neg hd.le,Real.rpow_one,← one_div,le_div_iff₀' hd]
  exact hh'

lemma absorption (hs : 4 ≤ σ) (hk : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L i : ℕ}, 0 < L → ∀ {X : Finset Blk}, IsPoly L i X →
      X.card ≤ 2 → ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ (φ : Field σ hσ X),
      (max (d ^ (-(1/4:ℝ))) (directionNorm σ hσ X φ)) ^ 6 ≤
        K * d ^ (-(6:ℝ)/4) * Real.exp (1/4 * d * quarticOn (blockRegion X) φ) * largeReg κ φ := by
  obtain ⟨A,hA,ha⟩ := pointwise_field_bound 6 σ hs κ (1/4) hk (by norm_num)
  refine ⟨A+1,by positivity,?_⟩
  intro L i hL Y hp hn d hd hd' φ
  have hv : (1/2 : ℝ≥0∞) ≤ volume (blockRegion Y \ ∅) := by
    obtain ⟨x,hx⟩ := hp.1.1
    rw [Set.sdiff_empty]
    refine le_trans (b := volume (cb x)) ?_ (measure_mono ?_)
    · rw [cb_vol,ENNReal.div_le_iff (by simp) (by simp)]
      simp
    · exact fun _ hz => Set.mem_biUnion hx hz
  have hu := ha hL hp (hn.trans (by decide)) ∅ MeasurableSet.empty (Set.empty_subset _) hv
    d hd hd' φ 6 le_rfl
  rw [Set.sdiff_empty] at hu
  push_cast at hu
  have hg := CubeSobolev.gradient_nn φ
  have hQ := PointwiseEstimates.quartic_nn (blockRegion Y) φ
  have h₁ : 1 ≤ Real.exp (1/4*d*quarticOn (blockRegion Y) φ) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 1 ≤ largeReg κ φ := Real.one_le_exp_iff.mpr (by positivity)
  rcases le_total (directionNorm σ hσ Y φ) (d ^ (-(1/4:ℝ))) with h | h
  · rw [max_eq_left h,← Real.rpow_mul_natCast hd.le,
      show -(1/4:ℝ) * (↑(6:ℕ)) = -6/4 by norm_num]
    exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ A+1)).trans
      ((le_mul_of_one_le_right (by positivity) h₁).trans (le_mul_of_one_le_right (by positivity) h₂))
  · rw [max_eq_right h]
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.exp_pos _).le)
      (zero_le_one.trans h₂))

lemma combine {F Q G : ℝ} (hF : 0 < F) (hd : 0 < d)
    {R : ℝ} (hr : R^6 ≤ K * d ^ (-(6:ℝ)/4) * Real.exp (1/4 * d * Q) * G) :
    F * d^2 * R^6 * Real.exp (-(d/4)*Q) ≤ F * K * d ^ (1/2:ℝ) * G := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ F*d^2)) (Real.exp_pos _).le).trans_eq ?_
  have h₁ : d^2 * d^(-(6:ℝ)/4) = d^(1/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hd]
    norm_num
  have h₂ : Real.exp (1/4*d*Q) * Real.exp (-(d/4)*Q) = 1 := by
    rw [← Real.exp_add,show 1/4*d*Q + -(d/4)*Q = 0 by ring, Real.exp_zero]
  rw [← h₁]
  conv_rhs => rw [← mul_one (_ * G),← h₂]
  ring

/-! 仅有一块或两块的连通集贡献。先在每个根的有限部分和上估计，
从而无需假设聚合物范数有限。 -/

def count : ℕ := 2 ^ ((2 * 14 + 1) ^ 3)
def weightCap (L : ℕ) (p : ℝ) := (2:ℝ) ^ (max p 0 * 2) * (L:ℝ)^10
def total (L : ℕ) (p : ℝ) (A : ℝ) := ((count:ℝ) + 1) * weightCap L p * A

lemma cap_pos (hL : 0 < L) (p : ℝ) : 0 < weightCap L p := by unfold weightCap; positivity

lemma cap_le (hL : 0 < L) (p : ℝ) (hn : X.card ≤ 2) :
    polymerWeight L p X ≤ ENNReal.ofReal (weightCap L p) := by
  apply ENNReal.ofReal_le_ofReal
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul (le_max_left _ _) (by exact_mod_cast hn) (Nat.cast_nonneg _) (le_max_right _ _)))
    (pow_le_pow_right₀ hl (by omega)) (by positivity) (by positivity)

lemma global_le (hL : 0 < L) (i : ℕ) (p : ℝ) (a : Finset Blk → ℝ≥0∞) {A d : ℝ}
    (hA : 0 < A) (hd : 0 < d)
    (hb : ∀ X, IsPoly L i X → X.card ≤ 2 → a X ≤ ENNReal.ofReal (A*d))
    (hz : ∀ X, 2 < X.card → a X = 0) :
    polymerNorm L i p a ≤ ENNReal.ofReal (total L p A * d) := by
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let T := S.filter fun Y => Y.val.card ≤ 2
  have ht : T.card ≤ count := by
    rw [← card_image_of_injective T Subtype.val_injective]
    apply card_small_le hL (i := i) (x := x.val)
    intro Y hy
    obtain ⟨Z,hz',rfl⟩ := mem_image.mp hy
    exact ⟨Z.property.1.1,(mem_filter.mp hz').2.trans (by decide),Z.property.1.2,Z.property.2⟩
  rw [← sum_filter_of_ne (p := fun Y => Y.val.card ≤ 2) (by
    intro Y _ hn; by_contra he; exact hn (by rw [hz _ (lt_of_not_ge he),mul_zero]))]
  have hw := cap_pos hL p
  refine (sum_le_sum (fun Y hy => mul_le_mul (cap_le hL p (mem_filter.mp hy).2)
    (hb _ Y.property.1 (mem_filter.mp hy).2) zero_le zero_le)).trans ?_
  rw [sum_const,← ENNReal.ofReal_mul hw.le,← ENNReal.ofReal_nsmul,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have ht' : (T.card:ℝ) ≤ count + 1 := by
    exact (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ weightCap L p * (A*d))).trans_eq
    (by unfold total; ring)

lemma weighted_zero (hn : 2 < X.card) (L i : ℕ) (g m : ℂ) (D : Sm) (w : WeightedKernels) :
    weighted (hσ := hσ) (X := X) L i g m D w = fun _ => 0 := by
  funext φ
  simp [weighted,localQ,tX_empty hn]

lemma jet_zero (n : ℕ) (h : ℝ) (φ : V) : Order.fieldJet n h (fun _ => 0) φ = 0 := by
  unfold Order.fieldJet
  apply sum_eq_zero
  intro j _
  cases j with
  | zero => simp [sharp]
  | succ j => simp [sharp]

lemma field_le (T : TraceBound σ hσ X) (hL : 0 < L) (hp : IsPoly L i X)
    (hn : X.card ≤ 2) (hB : 1 ≤ B) (hw : w.kernelNorm ≤ B)
    (hc : CovBound B D) (he : EvenCov D) (hg : ‖g‖ ≤ 3 * d) (hh : 0 < h)
    (hd : 0 < d) (hd' : d ≤ 1) (hh' : d * h^4 ≤ 1)
    (hs : Order.StablePotential n (hσ := hσ) (X := X) h h d (blockRegion X)
      (potential (blockRegion X) g m ((D : E3 → ℝ) 0)))
    (ha : ∀ φ : V, (max (d ^ (-(1/4:ℝ))) (q φ)) ^ 6 ≤
      K * d ^ (-(6:ℝ)/4) * Real.exp (1/4 * d * quarticOn (blockRegion X) φ) * largeReg κ φ) :
    Order.fieldNorm n h κ (weighted (hσ := hσ) (X := X) L i g m D w) ≤
      ENNReal.ofReal (fee n B * K * d ^ (1/2:ℝ)) := by
  refine iSup_le fun φ => ?_
  have hR : 0 < largeReg κ φ := Real.exp_pos _
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hR).ne'
    ENNReal.ofReal_ne_top,← ENNReal.ofReal_mul' hR.le]
  have h₁ : 1 ≤ d ^ (-(1/4:ℝ)) := radius_le hd (by simpa using hd')
  have ht := product_bound T hL hp hn hB hw hc he hg hh hs φ
    (h₁.trans (le_max_left _ (q φ))) ((radius_le hd hh').trans (le_max_left _ _)) (le_max_right _ _)
  exact ht.trans (ENNReal.ofReal_le_ofReal (combine (fee_pos n hB) hd (ha φ)))

lemma zero_le_bound (T : TraceBound σ hσ X) (hL : 0 < L) (hp : IsPoly L i X)
    (hn : X.card ≤ 2) (hB : 1 ≤ B) (hw : w.kernelNorm ≤ B)
    (hc : CovBound B D) (he : EvenCov D) (hg : ‖g‖ ≤ 3 * d) (hh : 0 < h)
    (hd : 0 < d) (hH : 1 ≤ H) (hh' : h ≤ H)
    (hs : Order.StablePotential n (hσ := hσ) (X := X) h h d (blockRegion X)
      (potential (blockRegion X) g m ((D : E3 → ℝ) 0))) :
    Order.zeroFieldNorm n h (weighted (hσ := hσ) (X := X) L i g m D w) ≤
      ENNReal.ofReal (fee n B * H^6 * d^2) := by
  have hH' := zero_le_one.trans hH
  have ht := product_bound T hL hp hn hB hw hc he hg hh hs 0 hH hh' (by simpa)
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  have hf := fee_pos n hB
  have hv := PointwiseEstimates.quartic_nn (blockRegion X) (0:V)
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv))).trans_eq (by ring)

end QEstimate

open QEstimate in
/-- 附录 A，B5(i)。两个阈值分开选择，`c₀` 不依赖 `L`、`H` 或 `p`。 -/
theorem localQ_uniform (n σ : ℕ) (hs : 4 ≤ σ) (B κ : ℝ) (hB : 1 ≤ B) (hk : 0 < κ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (L : ℕ), 1 ≤ L → ∀ (H p : ℝ), 1 ≤ H →
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (i : ℕ) (g m : ℂ) (w : WeightedKernels) (D : Sm) (d h hstar : ℝ),
      0 < d → d ≤ d₀ → d / 2 ≤ g.re → ‖g‖ ≤ 3 * d → ‖m‖ ≤ d → w.kernelNorm ≤ B →
      (∀ a ∈ mi 2, ∀ x, euclideanLength x ≤ 1 → |(pa a D : E3 → ℝ) x| ≤ B) →
      (∀ j x, (D : E3 → ℝ) (reflectE j x) = (D : E3 → ℝ) x) →
      0 < h → d * h^4 ≤ c₀^4 → 0 < hstar → hstar ≤ H →
      let K := fun X (φ : Field σ ((by decide : 2 ≤ 4).trans hs) X) =>
        localQ L i g D w φ * Complex.exp (-potential Set.univ g m ((D : E3 → ℝ) 0) φ)
      Order.globalFieldNorm (hσ := (by decide : 2 ≤ 4).trans hs) n L i p h κ K ≤
        ENNReal.ofReal (C * d ^ (1/2 : ℝ)) ∧
      Order.globalZeroNorm (hσ := (by decide : 2 ≤ 4).trans hs) n L i p hstar K ≤
        ENNReal.ofReal (C * d ^ 2) := by
  let hσ := (by decide : 2 ≤ 4).trans hs
  obtain ⟨c,hc,d₁,hd₁,stable⟩ := stable_potential_uniform n B hB
  obtain ⟨A,hA,ha⟩ := absorption (hσ := hσ) hs hk
  refine ⟨min c 1,by positivity,?_⟩
  intro L hL H p hH
  have hL' : 0 < L := hL
  have hH' := zero_lt_one.trans_le hH
  have hf := fee_pos n hB
  let M := fee n B * (A + H^6)
  have hM : 0 < M := by unfold M; positivity
  have ht : 0 < total L p M := mul_pos
    (mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg count) one_pos) (cap_pos hL' p)) hM
  refine ⟨total L p M,ht,min (min d₁ 1) (c^4 / H^4),by positivity,?_⟩
  intro i g m w D d h hstar hd hd₀ hr hg hm hw hD he hh hh' hs₁ hs₂
  let F := fun X => weighted (hσ := hσ) (X := X) L i g m D w
  have hd' := hd₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd'' := hd₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh₁ := hh'.trans (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 4)
  have hh₂ := hh'.trans (pow_le_one₀ (by positivity) (min_le_right _ _))
  have hstar' : d * hstar^4 ≤ c^4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.le hs₂ 4) hd.le).trans
      ((le_div_iff₀ (by positivity : 0 < H^4)).mp (hd₀.trans (min_le_right _ _)))
  have hcov : CovBound B D := hD
  have T (X : Finset Blk) : TraceBound σ hσ X := QEstimate.trace_bound hs
  have hstable (X : Finset Blk) (r : ℝ) (hr' : 0 < r) (hr'' : d * r^4 ≤ c^4) :=
    stable (T X) (blockRegion X) (region_meas _) (Set.Subset.refl _)
      g m ((D : E3 → ℝ) 0) d r r hd hd'' hr hg hm hcov.origin hr' hr' hr'' hr''
  constructor
  · refine global_le hL' i p (fun X => Order.fieldNorm n h κ (F X)) hM (by positivity) ?_ ?_
    · intro X hp hn
      refine (field_le (T X) hL' hp hn hB hw hcov he hg hh hd hd' hh₂
        (hstable X h hh hh₁) (ha hL' hp hn hd hd')).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) hf.le) (by positivity)
    · intro X hn
      simp [F,weighted_zero hn,Order.fieldNorm,jet_zero]
  · refine global_le hL' i p (fun X => Order.zeroFieldNorm n hstar (F X)) hM (by positivity) ?_ ?_
    · intro X hp hn
      refine (zero_le_bound (T X) hL' hp hn hB hw hcov he hg hs₁ hd hH hs₂
        (hstable X hstar hs₁ hstar')).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left hA.le) hf.le) (by positivity)
    · intro X hn
      simp [F,weighted_zero hn,Order.zeroFieldNorm,jet_zero]

namespace QEstimate

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

/-- 多控制一阶的混合方向导数，保证低阶导数在 `sharp` 下连续。
额外的一阶方向按 Sobolev 范数归一化，其余方向只用半范数。 -/
lemma sharp_continuous {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : Seminorm ℝ U} {M : ℝ} (hM : 0 ≤ M) (hT : ∀ u, p u ≤ M * ‖u‖)
    {n j : ℕ} {f : U → ℂ} (hf : ContDiff ℝ (n+1:ℕ) f)
    (H : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, ∀ φ : U, p φ ≤ R → Jets p φ R (n+1) C f)
    (hj : j ≤ n) (φ : U) : Tendsto (fun ψ => sharp p
      (iteratedFDeriv ℝ j f ψ - iteratedFDeriv ℝ j f φ)) (𝓝 φ) (𝓝 0) := by
    let R := max (max 1 M) (M * (‖φ‖ + 1))
    have h₁ : 1 ≤ R := (le_max_left _ _).trans (le_max_left ..)
    have h₂ : M ≤ R := (le_max_right _ _).trans (le_max_left ..)
    obtain ⟨C,hC⟩ := H R h₁
    have hb (ψ : U) (hψ : ψ ∈ Metric.ball φ 1) : Jets p ψ R (n+1) C f := by
      rw [Metric.mem_ball,dist_eq_norm] at hψ
      exact hC ψ ((hT ψ).trans ((mul_le_mul_of_nonneg_left
        (show ‖ψ‖ ≤ ‖φ‖+1 by linarith [norm_sub_norm_le ψ φ]) hM).trans (le_max_right ..)))
    have ht : Tendsto (fun ψ : U => C * ‖ψ - φ‖) (𝓝 φ) (𝓝 0) := by
      simpa only [id_eq,sub_self,norm_zero,mul_zero] using
        (((continuous_id.tendsto φ).sub_const φ).norm.const_mul C)
    have ht' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Metric.ball_mem_nhds φ one_pos] with ψ hψ
    refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    let m := fun i => (v i).val
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => U) ℂ m
    let F := E ∘ iteratedFDeriv ℝ j f
    have hd (x : U) := (hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast
      (show j < n+1 by omega))) x
    have hd' (x : U) : DifferentiableAt ℝ F x := E.differentiableAt.comp x (hd x)
    have hD (x : U) (hx : x ∈ Metric.ball φ 1) : ‖fderiv ℝ F x‖ ≤ C := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (hb x hx).nn fun u hu => ?_
      have hm (k) : p ((Fin.cons u m : Fin (j+1) → U) k) ≤ R := by
        cases k using Fin.cases
        · rw [Fin.cons_zero]
          exact (hT u).trans (by rwa [hu,mul_one])
        · rw [Fin.cons_succ]; exact (v _).property.trans h₁
      exact (congrArg norm (eval_deriv x u m (hd x))).trans_le
        ((hb x hx).bound (j+1) (by omega) _ hm)
    exact (convex_ball φ 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hd' x) hD (Metric.mem_ball_self one_pos) hψ

lemma activity_of_jets (n : ℕ) (T : TraceBound σ hσ X) (f : V → ℂ)
    (H : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, ∀ φ : V, q φ ≤ R → Jets q φ R (n+1) C f) :
    ∃ A : Order.Activity n σ hσ X, A.toFun = f := by
  obtain ⟨M,hM,hT⟩ := T
  obtain ⟨_,h₀⟩ := H 1 le_rfl
  have hf := (h₀ 0 (by simp)).smooth
  refine ⟨⟨f,hf.of_le (by simp),?_,fun _ hj => sharp_continuous hM hT hf H hj⟩,rfl⟩
  intro j hj φ
  obtain ⟨C,hC⟩ := H (max 1 (q φ)) (le_max_left ..)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun v =>
    ENNReal.ofReal_le_ofReal ?_)
  exact (hC φ (le_max_right ..)).bound j (by omega) _
    (fun i => (v i).property.trans (le_max_left ..))

end QEstimate

open QEstimate in
/-- 对一般带权核，未乘势的局部 Q 也给出任意有限阶的活动度。 -/
theorem localQ_activity (n σ : ℕ) (hs : 4 ≤ σ) {L i : ℕ} (hL : 0 < L)
    {X : Finset Blk} (g : ℂ) {B : ℝ} (hB : 1 ≤ B) {w : WeightedKernels}
    (hw : w.kernelNorm ≤ B) {D : Sm}
    (hc : ∀ a ∈ mi 2, ∀ x, euclideanLength x ≤ 1 → |(pa a D : E3 → ℝ) x| ≤ B)
    (he : ∀ j x, (D : E3 → ℝ) (reflectE j x) = (D : E3 → ℝ) x) :
    ∃ A : Order.Activity n σ ((by decide : 2 ≤ 4).trans hs) X,
      A.toFun = localQ L i g D w := by
  have T : TraceBound σ ((by decide : 2 ≤ 4).trans hs) X := QEstimate.trace_bound hs
  refine activity_of_jets n T _ (fun R hR => ?_)
  by_cases hp : IsPoly L i X
  · by_cases hn : X.card ≤ 2
    · exact ⟨_,fun φ hφ => local_jets (n+1) T hL hp hn hB hw hc he φ g hR le_rfl hφ⟩
    · unfold localQ
      simp only [tX_empty (show 3 ≤ X.card by omega),setIntegral_empty,mul_zero,ite_self]
      exact ⟨0,fun _ _ => Jets.const _ (by simp)⟩
  · unfold localQ
    simp only [if_neg hp]
    exact ⟨0,fun _ _ => Jets.const _ (by simp)⟩

end
end ConformalPhi4.BMS
