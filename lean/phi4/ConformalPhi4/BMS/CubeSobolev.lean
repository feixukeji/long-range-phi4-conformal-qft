import ConformalPhi4.BMSActivity
import ConformalPhi4.RieszU
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! 闭单位块上用二阶弱导数控制连续代表。

对位移密度 `b`，在 `y + t² • z` 处按 `b z` 取平均。对 `t` 求导时，
只微分换元后的测试函数，再用弱导数恒等式把空间导数移到场上。
两次中值估计控制所有 `0 < t ≤ 1` 的平均，最后由闭块上的连续性取回点值。
常数仅依赖固定的三维光滑密度。 -/
open MeasureTheory Filter Topology Set
open scoped ContDiff InnerProductSpace

namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling

namespace CubeSobolev
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-! 在位移坐标中取中心为 `center x - y` 的概率密度。缩放位移
为 `t²` 倍后，即使 `y` 是顶点，支集仍严格包含在块内部。 -/

def center (x : Blk) : E3 := fun i => x.pos i

structure Density (x : Blk) (y : E3) (M : ℝ) (b : Sm) : Prop where
  point : y ∈ cube x.pos
  mass : (∫ z, (b : E3 → ℝ) z) = 1
  bounds : ∀ z, (b : E3 → ℝ) z ∈ Icc 0 (M ^ 2)
  small : ∀ z, (b : E3 → ℝ) z ≠ 0 → ‖z - (center x - y)‖ ≤ 1 / 4

lemma density_exists : ∃ M : ℝ, 0 < M ∧
    ∀ (x : Blk) (y : E3), y ∈ cube x.pos → ∃ b : Sm, Density x y M b := by
  obtain ⟨f,hs,hc,hd,hf,h₀⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (0 : E3) (show (0:ℝ) < 1/4 by norm_num))
  let r := ∫ z, f z
  have hb (z : E3) : f z ∈ Icc 0 1 := hf ⟨z,rfl⟩
  have hr : 0 < r := hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc (fun z => (hb z).1) (h₀.trans_ne one_ne_zero)
  refine ⟨Real.sqrt r⁻¹, by positivity, fun x y hy => ?_⟩
  let b : Sm := ⟨fun z => r⁻¹ * f (z - (center x - y)),
    contDiff_const.mul (hd.comp (contDiff_id.sub contDiff_const))⟩
  refine ⟨b,hy,?_,?_,?_⟩
  · change (∫ z, r⁻¹ * f (z - (center x - y))) = 1
    rw [integral_const_mul, integral_sub_right_eq_self]
    exact inv_mul_cancel₀ hr.ne'
  · intro z
    rw [Real.sq_sqrt (by positivity)]
    exact ⟨mul_nonneg (by positivity : 0 ≤ r⁻¹) (hb _).1,
      mul_le_of_le_one_right (by positivity : 0 ≤ r⁻¹) (hb _).2⟩
  · intro z hz
    have h : z - (center x - y) ∈ Function.support f := right_ne_zero_of_mul hz
    have h' := Metric.mem_ball.mp (hs (subset_closure h))
    rw [dist_zero_right] at h'
    exact h'.le

variable {x : Blk} {y : E3} {M t : ℝ} {b g : Sm}

def Dominated (b g : Sm) : Prop := ∀ z, |(g : E3 → ℝ) z| ≤ (b : E3 → ℝ) z

lemma Density.self (h : Density x y M b) : Dominated b b :=
  fun z => (abs_of_nonneg (h.bounds z).1).le

lemma Density.center_dist (h : Density x y M b) : ‖center x - y‖ ≤ 1 / 2 := by
  rw [norm_sub_rev]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    fun i => mem_cube.mp h.point i

lemma Density.displacement (h : Density x y M b) {z : E3} (hz : (b : E3 → ℝ) z ≠ 0) :
    ‖z‖ ≤ 1 := by
  linarith [norm_sub_norm_le z (center x - y), h.small z hz, h.center_dist]

def moment (g : Sm) (i : Fin 3) : Sm :=
  ⟨fun z => z i * (g : E3 → ℝ) z, (contDiff_apply ℝ ℝ i).mul (sm g)⟩

lemma Density.moment_dom (h : Density x y M b) (hg : Dominated b g) (i : Fin 3) :
    Dominated b (moment g i) := by
  intro z
  change |z i * (g : E3 → ℝ) z| ≤ _
  rw [abs_mul]
  by_cases hz : (b : E3 → ℝ) z = 0
  · rw [abs_nonpos_iff.mp ((hg z).trans_eq hz),abs_zero,mul_zero,hz]
  have hi : |z i| ≤ 1 := (norm_le_pi_norm z i).trans (h.displacement hz)
  exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (hg z)

def test (y : E3) (g : Sm) (t : ℝ) : Sm :=
  shf y (scl (t⁻¹ ^ 6) (t⁻¹ ^ 2) g)

lemma test_apply (y : E3) (g : Sm) (t : ℝ) (w : E3) :
    (test y g t : E3 → ℝ) w = t⁻¹ ^ 6 * (g : E3 → ℝ) (t⁻¹ ^ 2 • (w - y)) := rfl

lemma Density.interior (h : Density x y M b) (hg : Dominated b g) (ht : t ∈ Ioc (0:ℝ) 1) :
    tsupport (test y g t : E3 → ℝ) ⊆ cubeInterior x := by
  have hl : 0 < t := ht.1
  have hu : t ^ 2 ≤ 1 := pow_le_one₀ hl.le ht.2
  let R := (1 - t ^ 2) * (1 / 2) + t ^ 2 * (1 / 4)
  have hr : R < 1/2 := by unfold R; nlinarith
  refine Set.Subset.trans (b := Metric.closedBall (center x) R)
    (closure_minimal ?_ Metric.isClosed_closedBall) ?_
  · intro w hw
    let z := t⁻¹ ^ 2 • (w - y)
    have hz : (g : E3 → ℝ) z ≠ 0 := right_ne_zero_of_mul hw
    have hn := (abs_pos.mpr hz).trans_le (hg z)
    have he : w - center x =
        (1 - t ^ 2) • (y - center x) + t ^ 2 • (z - (center x - y)) := by
      unfold z
      rw [smul_sub (t^2), smul_smul, inv_pow, mul_inv_cancel₀ (by positivity), one_smul,
        sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [Metric.mem_closedBall,dist_eq_norm,he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu),
      Real.norm_of_nonneg (sq_nonneg _),norm_sub_rev y]
    exact add_le_add (mul_le_mul_of_nonneg_left h.center_dist (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (h.small _ hn.ne') (sq_nonneg _))
  · intro w hw i _
    have hw' : ‖w - center x‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hw
    have hi : |w i - x.pos i| < 1/2 := (norm_le_pi_norm (w - center x) i).trans_lt
      (hw'.trans_lt hr)
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩

lemma Density.mass_test (h : Density x y M b) (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ w in cb x, (test y b t : E3 → ℝ) w) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw =>
    image_eq_zero_of_notMem_tsupport fun hw' =>
      hw (cubeInterior_subset_cb x (h.interior h.self ht hw')))]
  unfold test
  simp only [shf_apply]
  rw [integral_sub_right_eq_self]
  simp only [scl_apply]
  have hl := ht.1
  rw [integral_const_mul, Measure.integral_comp_smul volume (b : E3 → ℝ) (t⁻¹ ^ 2),
    show Module.finrank ℝ E3 = 3 by simp, abs_of_pos (by positivity), smul_eq_mul, h.mass,
    mul_one, ← pow_mul, mul_inv_cancel₀ (by positivity)]

lemma int_test (x : Blk) (ψ : Sm) : IntegrableOn (ψ : E3 → ℝ) (cb x) volume :=
  ((sm_cont ψ).continuousOn.integrableOn_compact (cube_compact x.pos)).mono_set cb_sub_cube

lemma Density.test_bound (h : Density x y M b) (hM : 0 < M)
    (hg : Dominated b g) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖smoothL2 x (test y g t)‖ ≤ M * t⁻¹ ^ 3 := by
  have hl := ht.1
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [smoothL2_norm_sq,qI]
  simp only [LinearMap.id_apply]
  refine (integral_mono (sq_int x (test y g t))
    ((int_test x (test y b t)).const_mul ((M * t⁻¹ ^ 3)^2)) (fun w => ?_)).trans_eq ?_
  · simp only [test_apply]
    let z := t⁻¹ ^ 2 • (w - y)
    calc
      _ = t⁻¹ ^ 12 * (|(g : E3 → ℝ) z| * |(g : E3 → ℝ) z|) := by
        rw [← sq, sq_abs]; unfold z; ring
      _ ≤ t⁻¹ ^ 12 * (M^2 * (b : E3 → ℝ) z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ((hg z).trans (h.bounds z).2)
          (hg z) (abs_nonneg _) (sq_nonneg _)) (by positivity)
      _ = _ := by unfold z; ring
  · rw [integral_const_mul,h.mass_test ht,mul_one]

/-! 对测试函数的尺度求导。所得散度在弱分部积分后给出下一级的平均。 -/

lemma pd_moment (g : Sm) (i : Fin 3) (z : E3) :
    (pd i (moment g i) : E3 → ℝ) z =
      z i * (pd i g : E3 → ℝ) z + (g : E3 → ℝ) z := by
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) i z).mul (sm_diff g z).hasFDerivAt
  rw [pd_apply,pd_apply]
  change fderiv ℝ ((fun v : E3 => v i) * (g : E3 → ℝ)) z _ = _
  rw [hd.fderiv]
  simp

def dtest (y : E3) (g : Sm) (t : ℝ) : Sm :=
  (-2 * t) • ∑ i, pd i (test y (moment g i) t)

lemma dtest_apply (y : E3) (g : Sm) (t : ℝ) (w : E3) :
    (dtest y g t : E3 → ℝ) w =
      -2 * t * ∑ i, (t⁻¹ ^ 6 * t⁻¹ ^ 2) *
        (pd i (moment g i) : E3 → ℝ) (t⁻¹ ^ 2 • (w - y)) := by
  simp only [dtest, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    Submodule.coe_sum, Finset.sum_apply, test, pd_shf, pd_scl, shf_apply, scl_apply]

lemma test_deriv (y : E3) (g : Sm) (w : E3) (ht : 0 < t) :
    HasDerivAt (fun s => (test y g s : E3 → ℝ) w) ((dtest y g t : E3 → ℝ) w) t := by
  have hi : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / t ^ 2) t := (hasDerivAt_id' t).inv ht.ne'
  have hv := (hi.pow 2).smul_const (w - y)
  have hc := (sm_diff g (t⁻¹ ^ 2 • (w - y))).hasFDerivAt.comp_hasDerivAt t hv
  rw [dtest_apply]
  refine ((hi.pow 6).mul hc).congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, map_smul, smul_eq_mul, pd_moment, Pi.smul_apply]
  rw [fd_ev (g : E3 → ℝ) _ (w - y)]
  simp only [Fin.sum_univ_three, ev, pd_apply]
  push_cast
  field_simp
  ring

lemma dtest_cont (y : E3) (g : Sm) {D : Set (ℝ × E3)} (hD : ∀ z ∈ D, 0 < z.1) :
    ContinuousOn (fun z : ℝ × E3 => (dtest y g z.1 : E3 → ℝ) z.2) D := by
  simp only [dtest_apply]
  have hi : ContinuousOn (fun z : ℝ × E3 => z.1⁻¹) D :=
    continuousOn_fst.inv₀ fun z hz => (hD z hz).ne'
  exact (continuousOn_const.mul continuousOn_fst).mul
    (continuousOn_finsetSum _ fun i _ => ((hi.pow 6).mul (hi.pow 2)).mul
      ((sm_cont _).comp_continuousOn ((hi.pow 2).smul (continuousOn_snd.sub continuousOn_const))))

def avg (u : BlockL2 x) (y : E3) (g : Sm) (t : ℝ) : ℝ :=
  ⟪u, smoothL2 x (test y g t)⟫_ℝ

lemma pair_eq (u : BlockL2 x) (ψ : Sm) :
    ⟪u, smoothL2 x ψ⟫_ℝ = ∫ w in cb x, u w * (ψ : E3 → ℝ) w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothL2_ae x ψ] with w hw
  simp [hw,mul_comm]

lemma pair_int (u : BlockL2 x) (ψ : Sm) :
    IntegrableOn (fun w => u w * (ψ : E3 → ℝ) w) (cb x) volume := by
  have h : MemLp (ψ : E3 → ℝ) 2 (volume.restrict (cb x)) :=
    (Lp.memLp (smoothL2 x ψ)).ae_eq (smoothL2_ae x ψ)
  exact (Lp.memLp u).integrable_mul h

lemma avg_deriv_test (u : BlockL2 x) (y : E3) (g : Sm) (ht : 0 < t) :
    HasDerivAt (avg u y g) ⟪u, smoothL2 x (dtest y g t)⟫_ℝ t := by
  let I := Icc (t/2) (2*t)
  have hp (s : ℝ) (hs : s ∈ I) : 0 < s := (half_pos ht).trans_le hs.1
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (cube_compact x.pos)).exists_bound_of_continuousOn
    (dtest_cont y g (D := I ×ˢ cube x.pos) (fun z hz => hp _ hz.1))
  have hu : Integrable u (volume.restrict (cb x)) := (Lp.memLp u).integrable (by norm_num)
  unfold avg
  simp only [pair_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s w => u w * (test y g s : E3 → ℝ) w)
    (F' := fun s w => u w * (dtest y g s : E3 → ℝ) w)
    hI (Eventually.of_forall fun _ => (pair_int u _).aestronglyMeasurable) (pair_int u _)
    (pair_int u _).aestronglyMeasurable ?_ (hu.norm.mul_const K) ?_).2
  · filter_upwards [ae_restrict_mem (cb_meas x)] with w hw s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK (s,w) ⟨hs,cb_sub_cube hw⟩) (norm_nonneg _)
  · exact Eventually.of_forall fun w s hs => (test_deriv y g w (hp _ hs)).const_mul _

def Weak (u : BlockL2 x) (v : Fin 3 → BlockL2 x) : Prop :=
  ∀ (i : Fin 3) (ψ : Sm), tsupport (ψ : E3 → ℝ) ⊆ cubeInterior x →
    ⟪u, smoothL2 x (pd i ψ)⟫_ℝ = -⟪v i, smoothL2 x ψ⟫_ℝ

lemma Density.avg_deriv (h : Density x y M b) (hg : Dominated b g)
    {u : BlockL2 x} {v : Fin 3 → BlockL2 x} (hw : Weak u v) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (avg u y g) (2 * t * ∑ i, avg (v i) y (moment g i) t) t := by
  have hd := avg_deriv_test u y g ht.1
  rw [dtest,map_smul,real_inner_smul_right,map_sum,inner_sum] at hd
  have he (i : Fin 3) := hw i _ (h.interior (h.moment_dom hg i) ht)
  simp only [he,Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg] at hd
  exact hd

/-! 两次使用中值定理。二阶项的 L² 界给出 `t⁻³`。对一阶
平均将自变量换成 `s = 1/t`，于是其导数一致有界；再回到 `t`，
得到零阶平均的导数一致有界。 -/

lemma sum_three (f : Fin 3 → ℝ) {K : ℝ} (hf : ∀ i, |f i| ≤ K) :
    |∑ i, f i| ≤ 3 * K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq ?_)
  simp

lemma inverse_bound {A B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (ha : |A 1| ≤ K)
    (hd : ∀ r ∈ Ioc (0:ℝ) 1, HasDerivAt A (2 * r * B r) r)
    (hb : ∀ r ∈ Ioc (0:ℝ) 1, |B r| ≤ 3 * (K * r⁻¹ ^ 3))
    (ht : t ∈ Ioc (0:ℝ) 1) : |A t| ≤ 7 * K * t⁻¹ := by
  let G : ℝ → ℝ := fun s => A s⁻¹
  let D : ℝ → ℝ := fun s => (2 * s⁻¹ * B s⁻¹) * (-1 / s ^ 2)
  have hs (s : ℝ) (hs : s ∈ Ici (1:ℝ)) : s⁻¹ ∈ Ioc (0:ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le hs), inv_le_one_of_one_le₀ hs⟩
  have hD (s : ℝ) (h : s ∈ Ici (1:ℝ)) : HasDerivAt G (D s) s :=
    (hd _ (hs s h)).comp s ((hasDerivAt_id' s).inv (zero_lt_one.trans_le h).ne')
  have hB (s : ℝ) (h : s ∈ Ici (1:ℝ)) : ‖D s‖ ≤ 6 * K := by
    have hpos : 0 < s := zero_lt_one.trans_le h
    rw [Real.norm_eq_abs,show D s = -(2 * s⁻¹ ^ 3 * B s⁻¹) by unfold D; field_simp,
      abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2 * s⁻¹ ^ 3)]
    refine (mul_le_mul_of_nonneg_left (hb _ (hs s h)) (by positivity : 0 ≤ 2 * s⁻¹ ^ 3)).trans_eq ?_
    rw [inv_inv]
    field_simp
    ring
  have ht' := one_le_inv₀ ht.1 |>.mpr ht.2
  have hh := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := D) (fun s h => (hD s h).hasDerivWithinAt) hB
    (show 1 ∈ Ici (1:ℝ) by simp) ht'
  simp only [G,inv_inv,inv_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht')] at hh
  linarith [abs_sub_abs_le_abs_sub (A t) (A 1), mul_nonneg hK (inv_nonneg.mpr ht.1.le)]

lemma direct_bound {A B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (ha : |A 1| ≤ K)
    (hd : ∀ r ∈ Ioc (0:ℝ) 1, HasDerivAt A (2 * r * B r) r)
    (hb : ∀ r ∈ Ioc (0:ℝ) 1, |B r| ≤ 3 * (7 * K * r⁻¹))
    (ht : t ∈ Ioc (0:ℝ) 1) : |A t| ≤ 43 * K := by
  have hB (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) : ‖2 * r * B r‖ ≤ 42 * K := by
    have hp := hr.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2 * r)]
    refine (mul_le_mul_of_nonneg_left (hb _ hr) (by positivity : 0 ≤ 2 * r)).trans_eq ?_
    field_simp
    ring
  have hh := (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := A) (f' := fun r => 2 * r * B r) (fun s h => (hd s h).hasDerivWithinAt)
    hB (right_mem_Ioc.mpr one_pos) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hh
  linarith [abs_sub_abs_le_abs_sub (A t) (A 1), mul_nonneg hK ht.1.le]

variable {N : ℝ} {u : BlockL2 x} {v : Fin 3 → BlockL2 x}

lemma Density.avg_le (h : Density x y M b) (hM : 0 < M) (hg : Dominated b g)
    (hu : ‖u‖ ≤ N) (ht : t ∈ Ioc (0:ℝ) 1) :
    |avg u y g t| ≤ N * M * t⁻¹ ^ 3 := by
  rw [mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hu (h.test_bound hM hg ht) (norm_nonneg _) ((norm_nonneg _).trans hu))

lemma Density.first_bound (h : Density x y M b) (hM : 0 < M) (hg : Dominated b g)
    (hw : Weak u v) (hu : ‖u‖ ≤ N) (hv : ∀ i, ‖v i‖ ≤ N)
    (ht : t ∈ Ioc (0:ℝ) 1) : |avg u y g t| ≤ 7 * (N * M) * t⁻¹ := by
  have hN := (norm_nonneg _).trans hu
  refine inverse_bound (B := fun r => ∑ i, avg (v i) y (moment g i) r)
    (by positivity) ?_ (fun r hr => h.avg_deriv hg hw hr) ?_ ht
  · simpa using h.avg_le hM hg hu (right_mem_Ioc.mpr one_pos)
  · exact fun r hr => sum_three _ fun i => h.avg_le hM (h.moment_dom hg i) (hv i) hr

lemma Density.uniform_bound (h : Density x y M b) (hM : 0 < M)
    {w : Fin 3 → Fin 3 → BlockL2 x} (hw : Weak u v) (hw' : ∀ i, Weak (v i) (w i))
    (hu : ‖u‖ ≤ N) (hv : ∀ i, ‖v i‖ ≤ N) (hw₀ : ∀ i j, ‖w i j‖ ≤ N)
    (ht : t ∈ Ioc (0:ℝ) 1) : |avg u y b t| ≤ 43 * (N * M) := by
  have hN := (norm_nonneg _).trans hu
  refine direct_bound (B := fun r => ∑ i, avg (v i) y (moment b i) r)
    (by positivity) ?_ (fun r hr => h.avg_deriv h.self hw hr) ?_ ht
  · simpa using h.avg_le hM h.self hu (right_mem_Ioc.mpr one_pos)
  · exact fun r hr => sum_three _ fun i =>
      h.first_bound hM (h.moment_dom h.self i) (hw' i) (hv i) (hw₀ i) hr

lemma Density.point_bound (h : Density x y M b) {f : E3 → ℝ} {K : ℝ}
    (hc : ContinuousOn f (cube x.pos)) (hf : f =ᵐ[volume.restrict (cb x)] u)
    (ha : ∀ r ∈ Ioc (0:ℝ) 1, |avg u y b r| ≤ K) : |f y| ≤ K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousWithinAt_iff.mp (hc y h.point) ε hε
  let r := min (δ / 2) 1
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩
  have hs : r^2 < δ := by
    have hl : r ≤ δ/2 := min_le_left _ _
    nlinarith [hr.1,hr.2]
  let ψ := test y b r
  have hm : (∫ z in cb x, (ψ : E3 → ℝ) z) = 1 := h.mass_test hr
  have he : avg u y b r - f y = ∫ z in cb x,
      (u z * (ψ : E3 → ℝ) z - f y * (ψ : E3 → ℝ) z) := by
    rw [integral_sub (pair_int u ψ) ((int_test x ψ).const_mul (f y)),integral_const_mul,
      hm,mul_one,avg,pair_eq]
  have hb : |avg u y b r - f y| ≤ ε := by
    rw [he]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      ((pair_int u ψ).sub ((int_test x ψ).const_mul (f y))).norm
      ((int_test x ψ).const_mul ε) ?_).trans_eq ?_)
    · filter_upwards [hf,ae_restrict_mem (cb_meas x)] with z hz hz'
      rw [Pi.sub_apply,← sub_mul,← hz,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hp : 0 ≤ (ψ : E3 → ℝ) z := mul_nonneg (by positivity : 0 ≤ r⁻¹ ^ 6) (h.bounds _).1
      rw [abs_of_nonneg hp]
      by_cases h0 : (ψ : E3 → ℝ) z = 0
      · simp [h0]
      have hn : (b : E3 → ℝ) (r⁻¹ ^ 2 • (z - y)) ≠ 0 := right_ne_zero_of_mul h0
      have hd : dist z y < δ := by
        have hi := h.displacement hn
        have hr' := hr.1
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), inv_pow, inv_mul_le_iff₀
          (by positivity), mul_one] at hi
        rw [dist_eq_norm]
        exact hi.trans_lt hs
      exact mul_le_mul_of_nonneg_right (hc' (cb_sub_cube hz') hd).le hp
    · rw [integral_const_mul,hm,mul_one]
  linarith [ha r hr, abs_sub_abs_le_abs_sub (f y) (avg u y b r),abs_sub_comm (f y) (avg u y b r)]

/-! 相邻多重指标的弱导数关系。这里也用于阶数为三和四的分量，
无需给它们选择连续代表。 -/

lemma order_add_one (a : MultiIndex) (i : Fin 3) :
    order (a + Pi.single i 1) = order a + 1 := by
  fin_cases i <;> simp [order] <;> omega

lemma pd_pow_comm (i j : Fin 3) (n : ℕ) (ψ : Sm) :
    pd i (((pd j : Module.End ℝ Sm) ^ n) ψ) =
      ((pd j : Module.End ℝ Sm) ^ n) (pd i ψ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, pd_comm, ih, Module.End.mul_apply]

lemma test_add_one (a : MultiIndex) (i : Fin 3) (ψ : Sm) :
    testDeriv (a + Pi.single i 1) ψ = testDeriv a (pd i ψ) := by
  fin_cases i <;> simp [testDeriv, pow_succ, Module.End.mul_apply, pd_pow_comm]

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

def inc (a : {a // a ∈ mi σ}) (ha : order a.val < σ) (i : Fin 3) : {a // a ∈ mi σ} :=
  ⟨a.val + Pi.single i 1,mem_mi.mpr ((order_add_one a.val i).trans_le ha)⟩

lemma inc_ne (a : {a // a ∈ mi σ}) (ha : order a.val < σ) (i : Fin 3) : (inc a ha i).val ≠ 0 := by
  intro hz
  have h : order (inc a ha i).val = order a.val + 1 := order_add_one a.val i
  rw [hz, show order 0 = 0 by rfl] at h
  omega

lemma field_weak (φ : Field σ hσ X) (p : X) (a : {a // a ∈ mi σ}) (ha : order a.val < σ) :
    Weak ((φ.val.ofLp p).ofLp a) (fun i => (φ.val.ofLp p).ofLp (inc a ha i)) := by
  intro i ψ hψ
  have hp : tsupport (pd i ψ : E3 → ℝ) ⊆ cubeInterior p.val := by
    refine Set.Subset.trans (closure_minimal ?_ isClosed_closure) hψ
    intro z hz
    by_contra hn
    exact hz (by rw [pd_apply,fderiv_of_notMem_tsupport ℝ hn,zero_apply])
  rw [φ.property.1 p a _ hp, φ.property.1 p (inc a ha i) ψ hψ]
  simp only [inc,order_add_one,test_add_one,pow_succ]
  ring

def energy (φ : Field σ hσ X) (a : MultiIndex) :=
  (if a = 0 then massEnergy φ else 0) + gradientEnergy φ

lemma gradient_nn (φ : Field σ hσ X) : 0 ≤ gradientEnergy φ := by
  unfold gradientEnergy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg le_rfl (sq_nonneg _)

lemma mass_nn (φ : Field σ hσ X) : 0 ≤ massEnergy φ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_nn (φ : Field σ hσ X) (a : MultiIndex) : 0 ≤ energy φ a :=
  add_nonneg (ite_nonneg (mass_nn φ) le_rfl) (gradient_nn φ)

lemma energy_bound (φ : Field σ hσ X) (p : X) (a : MultiIndex) (c : {a // a ∈ mi σ})
    (hc : c.val = 0 → a = 0) :
    ‖(φ.val.ofLp p).ofLp c‖ ≤ Real.sqrt (energy φ a) := by
  apply Real.le_sqrt_of_sq_le
  unfold energy
  by_cases hz : c.val = 0
  · rw [if_pos (hc hz), show c = zeroIndex σ from Subtype.ext hz]
    refine le_add_of_le_of_nonneg ?_ (gradient_nn φ)
    exact Finset.single_le_sum (f := fun q : X => ‖(φ.val.ofLp q).ofLp (zeroIndex σ)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  · refine le_add_of_nonneg_of_le (ite_nonneg (mass_nn φ) le_rfl) ?_
    let F (q : X) (d : {a // a ∈ mi σ}) : ℝ :=
      if d.val = 0 then 0 else ‖(φ.val.ofLp q).ofLp d‖ ^ 2
    have hF (q : X) (d : {a // a ∈ mi σ}) : 0 ≤ F q d := ite_nonneg le_rfl (sq_nonneg _)
    calc
      _ = F p c := (if_neg hz).symm
      _ ≤ ∑ d, F p d := Finset.single_le_sum (f := F p) (fun d _ => hF p d) (Finset.mem_univ c)
      _ ≤ gradientEnergy φ := Finset.single_le_sum (f := fun q : X => ∑ d, F q d)
        (fun q _ => Finset.sum_nonneg fun d _ => hF q d) (Finset.mem_univ p)

lemma trace_bound (hs : 4 ≤ σ) (φ : Field σ hσ X) (p : X) (a : {a // a ∈ mi 2})
    (h : Density p.val y M b) (hM : 0 < M) :
    |fieldTrace φ p a y| ≤ 43 * (Real.sqrt (energy φ a.val) * M) := by
  let c : {d // d ∈ mi σ} := ⟨a.val, mem_mi.mpr ((mem_mi.mp a.property).trans hσ)⟩
  have hc : order c.val ≤ 2 := mem_mi.mp a.property
  have hc' : order c.val < σ := by omega
  have hd (i : Fin 3) : order (inc c hc' i).val < σ := by
    change order (c.val + Pi.single i 1) < σ
    rw [order_add_one]
    omega
  obtain ⟨hcont,he⟩ := (fieldHasTraces φ).1 p a
  refine h.point_bound hcont he fun t ht => ?_
  exact h.uniform_bound hM (field_weak φ p c hc')
    (fun i => field_weak φ p (inc c hc' i) (hd i))
    (energy_bound φ p a.val c (fun h => h))
    (fun i => energy_bound φ p a.val _ (fun hz => (inc_ne c hc' i hz).elim))
    (fun i j => energy_bound φ p a.val _ (fun hz => (inc_ne _ (hd i) j hz).elim)) ht

end
end CubeSobolev

open CubeSobolev in
/-- 单位闭块上的二阶 Sobolev 估计。正阶分量的界只使用正阶能量。 -/
theorem cube_sobolev (σ : ℕ) (hs : 4 ≤ σ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X : Finset Blk} (φ : Field σ ((by decide : 2 ≤ 4).trans hs) X)
      (x : X) (a : {a // a ∈ mi 2}) (y : E3), y ∈ cube x.val.pos →
      |fieldTrace φ x a y| ^ 2 ≤ C * ((if a.val = 0 then massEnergy φ else 0) + gradientEnergy φ) := by
  obtain ⟨M,hM,h⟩ := density_exists
  refine ⟨(43 * M)^2, by positivity, ?_⟩
  intro X φ x a y hy
  obtain ⟨b,hb⟩ := h x.val y hy
  refine (pow_le_pow_left₀ (abs_nonneg _) (trace_bound hs φ x a hb hM) 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (energy_nn _ _)]
  change _ = (43 * M)^2 * energy φ a.val
  ring

end ConformalPhi4.BMS
