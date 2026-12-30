/-
`C^∞(ℝ³)` 满足 `Fld`、`FSp`、`Crd`。
-/
import ConformalPhi4.FieldC

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice

/-- 闭方体。 -/
def cube (a : Fin 3 → ℤ) : Set E3 := Icc (fun k => (a k : ℝ) - 1 / 2) fun k => (a k : ℝ) + 1 / 2

lemma mem_cube {a : Fin 3 → ℤ} {y : E3} : y ∈ cube a ↔ ∀ k, |y k - a k| ≤ 1 / 2 := by
  simp only [cube, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h k => ⟨by linarith [h.1 k], by linarith [h.2 k]⟩, fun h => ⟨fun k => by linarith [(h k).1],
    fun k => by linarith [(h k).2]⟩⟩

lemma cube_compact (a : Fin 3 → ℤ) : IsCompact (cube a) := isCompact_Icc

instance (a : Fin 3 → ℤ) : CompactSpace (cube a) := isCompact_iff_compactSpace.1 (cube_compact a)

lemma cube_convex (a : Fin 3 → ℤ) : Convex ℝ (cube a) := convex_Icc _ _

lemma cb_sub_cube {x : Blk} : cb x ⊆ cube x.pos := fun _ hy => mem_cube.2 fun k =>
  abs_le.2 ⟨by linarith [(hy k).1], by linarith [(hy k).2]⟩

lemma ctr_mem (a : Fin 3 → ℤ) : (fun k => (a k : ℝ)) ∈ cube a := mem_cube.2 fun k => by simp

/-- 限制到闭方体。 -/
noncomputable def resL (a : Fin 3 → ℤ) : Sm →ₗ[ℝ] C(↥(cube a), ℝ) where
  toFun φ := ⟨fun y => (φ : E3 → ℝ) y, (sm_cont φ).comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by ext y; rfl

/-- 闭方体上的上确界范数。 -/
noncomputable def S (a : Fin 3 → ℤ) : Seminorm ℝ Sm := (normSeminorm ℝ C(↥(cube a), ℝ)).comp (resL a)

lemma le_S {a : Fin 3 → ℤ} (φ : Sm) {y : E3} (hy : y ∈ cube a) : |(φ : E3 → ℝ) y| ≤ S a φ :=
  ContinuousMap.norm_coe_le_norm (resL a φ) ⟨y, hy⟩

lemma S_le {a : Fin 3 → ℤ} (φ : Sm) {M : ℝ} (h : ∀ y ∈ cube a, |(φ : E3 → ℝ) y| ≤ M) : S a φ ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h _ (ctr_mem a))
  exact (ContinuousMap.norm_le (resL a φ) hM).2 fun y => h y y.2

/-- `|α| ≤ n` 的多重指标。 -/
def mi (n : ℕ) : Finset (Fin 3 → ℕ) := (Fintype.piFinset fun _ => Finset.range (n + 1)).filter fun α => α 0 + α 1 + α 2 ≤ n

lemma mem_mi {n : ℕ} {α : Fin 3 → ℕ} : α ∈ mi n ↔ α 0 + α 1 + α 2 ≤ n := by
  rw [mi, Finset.mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  intro h k
  rw [Finset.mem_range]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- 方体上的 `C²` 范数。 -/
noncomputable def C2 (a : Fin 3 → ℤ) : Seminorm ℝ Sm := (mi 2).sup fun α => (S a).comp (pa α)

lemma le_C2 {a : Fin 3 → ℤ} (φ : Sm) {α : Fin 3 → ℕ} (hα : α 0 + α 1 + α 2 ≤ 2) {y : E3} (hy : y ∈ cube a) :
    |(pa α φ : E3 → ℝ) y| ≤ C2 a φ := by
  have h1 : (S a).comp (pa α) ≤ C2 a := Finset.le_sup (f := fun α => (S a).comp (pa α)) (mem_mi.2 hα)
  exact (le_S (pa α φ) hy).trans (h1 φ)

lemma C2_le {a : Fin 3 → ℤ} (φ : Sm) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 ≤ 2 → ∀ y ∈ cube a, |(pa α φ : E3 → ℝ) y| ≤ M) : C2 a φ ≤ M :=
  Seminorm.finset_sup_apply_le hM fun α hα => S_le (pa α φ) (h α (mem_mi.1 hα))

lemma eq_zero_of_C2 {a : Fin 3 → ℤ} {φ : Sm} (h : C2 a φ = 0) (α : Fin 3 → ℕ) : ∀ y ∈ cube a, (pa α φ : E3 → ℝ) y = 0 := by
  set U : Set E3 := Set.pi univ fun k => Ioo ((a k : ℝ) - 1 / 2) ((a k : ℝ) + 1 / 2) with hU
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hcl : closure U = cube a := by
    rw [hU, closure_pi_set, cube, ← pi_univ_Icc]
    refine Set.pi_congr rfl fun k _ => ?_
    exact closure_Ioo (by linarith)
  have h0 : ∀ y ∈ U, (φ : E3 → ℝ) y = 0 := fun y hy => by
    have h1 := le_C2 (a := a) φ (α := 0) (by simp) (hcl ▸ subset_closure hy)
    rw [h, pa_zero] at h1
    exact abs_nonpos_iff.1 h1
  have h2 := pa_loc hUo α h0
  have h3 : cube a ⊆ {y | (pa α φ : E3 → ℝ) y = 0} := by
    rw [← hcl]
    exact closure_minimal (fun y hy => h2 y hy) (isClosed_eq (sm_cont _) continuous_const)
  exact fun y hy => h3 hy

/-- 参数：`h`、`Δ`、调节子的导数阶 `σ`、系数 `κ`、`α₀`。 -/
structure CPar where
  h : ℝ
  dφ : ℝ
  σ : ℕ
  κ : ℝ
  α₀ : ℝ
  h16 : 30 ≤ h
  d0 : 0 ≤ dφ
  κ0 : 0 ≤ κ
  α0 : 0 ≤ α₀

variable (P : CPar) (L : ℕ)

/-- 第 `j` 层的场 `L^{jΔ} φ(L^j ·)`。 -/
noncomputable def lv (j : ℕ) : Sm →ₗ[ℝ] Sm := scl ((L : ℝ) ^ ((j : ℝ) * P.dφ)) ((L : ℝ) ^ j)

lemma lv_apply (j : ℕ) (φ : Sm) (y : E3) :
    (lv P L j φ : E3 → ℝ) y = (L : ℝ) ^ ((j : ℝ) * P.dφ) * (φ : E3 → ℝ) ((L : ℝ) ^ j • y) := rfl

lemma lv_succ (hL : 0 < L) (j : ℕ) (φ : Sm) : lv P L (j + 1) φ = scl ((L : ℝ) ^ P.dφ) L (lv P L j φ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  ext y
  rw [lv_apply, scl_apply, lv_apply, smul_smul, ← pow_succ, ← mul_assoc, ← Real.rpow_add hL']
  congr 2
  push_cast; ring

/-- 平方可积性。 -/
lemma sq_int (x : Blk) (φ : Sm) : IntegrableOn (fun y => (φ : E3 → ℝ) y ^ 2) (cb x) volume :=
  (((sm_cont φ).pow 2).continuousOn.integrableOn_compact (cube_compact x.pos)).mono_set cb_sub_cube

/-- `∫_{cb x} (T φ)²`，`T` 线性。 -/
noncomputable def qI (x : Blk) (T : Sm →ₗ[ℝ] Sm) (φ : Sm) : ℝ := ∫ y in cb x, (T φ : E3 → ℝ) y ^ 2

lemma qI_nonneg (x : Blk) (T : Sm →ₗ[ℝ] Sm) (φ : Sm) : 0 ≤ qI x T φ := integral_nonneg fun _ => sq_nonneg _

lemma qI_cvx (x : Blk) (T : Sm →ₗ[ℝ] Sm) : ConvexOn ℝ univ (qI x T) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [qI, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((sq_int x _).const_mul s) ((sq_int x _).const_mul t)]
  refine integral_mono (sq_int x _) (((sq_int x _).const_mul s).add ((sq_int x _).const_mul t)) fun y => ?_
  have h1 : (T (s • a + t • b) : E3 → ℝ) y = s * (T a : E3 → ℝ) y + t * (T b : E3 → ℝ) y := by
    rw [map_add, map_smul, map_smul]; rfl
  simp only [h1]
  have h2 : t = 1 - s := by linarith
  subst h2
  nlinarith [mul_nonneg hs ht, sq_nonneg ((T a : E3 → ℝ) y - (T b : E3 → ℝ) y),
    mul_nonneg (mul_nonneg hs ht) (sq_nonneg ((T a : E3 → ℝ) y - (T b : E3 → ℝ) y))]

lemma qI_meas (x : Blk) {T : Sm →ₗ[ℝ] Sm} (hT : Measurable T) : Measurable (qI x T) := by
  have h1 : Measurable fun q : Sm × E3 => (T q.1 : E3 → ℝ) q.2 ^ 2 :=
    (joint_meas.comp ((hT.comp measurable_fst).prodMk measurable_snd)).pow_const 2
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cb x))).measurable

lemma qI_smul (x : Blk) (T : Sm →ₗ[ℝ] Sm) (t : ℝ) (φ : Sm) : qI x T (t • φ) = t ^ 2 * qI x T φ := by
  rw [qI, qI, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : (T (t • φ) : E3 → ℝ) y = t * (T φ : E3 → ℝ) y := by rw [map_smul]; rfl
  simp only [h1]; ring

/-- 半范数 `h⁻¹ ‖L^{jΔ} φ(L^j ·)‖_{C²}`。 -/
noncomputable def pn (x : Blk) : Seminorm ℝ Sm := (C2 x.pos).comp (P.h⁻¹ • lv P L x.lev)

lemma hpos : 0 < P.h := by linarith [P.h16]

lemma pn_apply (x : Blk) (φ : Sm) : pn P L x φ = P.h⁻¹ * C2 x.pos (lv P L x.lev φ) := by
  change C2 x.pos (P.h⁻¹ • lv P L x.lev φ) = _
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos P))]

lemma C2_up (hL : Odd L) (x : Blk) (φ : Sm) :
    C2 x.pos (lv P L x.lev φ) ≤ C2 (par L x.pos) (lv P L (x.lev + 1) φ) := by
  have hL0 : 0 < L := hL.pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  refine C2_le _ (apply_nonneg _ _) fun α hα y hy => ?_
  have hz : (L : ℝ)⁻¹ • y ∈ cube (par L x.pos) := by
    rw [mem_cube] at hy ⊢
    intro k
    have h1 : (2 * |(x.pos k : ℝ) - L * (par L x.pos k : ℤ)|) ≤ L - 1 := by
      have := par_bound hL (x.pos k)
      exact_mod_cast this
    have h2 := abs_sub_le (y k) (x.pos k) (L * (par L x.pos k : ℤ))
    have h3 : (L : ℝ)⁻¹ * y k - (par L x.pos k : ℤ) = (L : ℝ)⁻¹ * (y k - L * (par L x.pos k : ℤ)) := by
      field_simp
    change |(L : ℝ)⁻¹ * y k - (par L x.pos k : ℤ)| ≤ 1 / 2
    rw [h3, abs_mul, abs_of_pos (inv_pos.2 hL'), inv_mul_le_iff₀ hL']
    have := hy k
    linarith
  have h1 := le_C2 (lv P L (x.lev + 1) φ) hα hz
  rw [lv_succ P L hL0, pa_scl, scl_apply, smul_inv_smul₀ hL'.ne', abs_mul] at h1
  refine le_trans ?_ (h1.trans (by rw [lv_succ P L hL0]))
  have h2 : 1 ≤ (L : ℝ) ^ P.dφ * (L : ℝ) ^ (α 0 + α 1 + α 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL1 P.d0) (one_le_pow₀ hL1)
  exact le_mul_of_one_le_left (abs_nonneg _) (h2.trans (le_abs_self _))

lemma lv_eq {x : Blk} {φ ψ : Sm} (h : pn P L x (φ - ψ) = 0) (α : Fin 3 → ℕ) :
    ∀ y ∈ cube x.pos, (pa α (lv P L x.lev φ) : E3 → ℝ) y = (pa α (lv P L x.lev ψ) : E3 → ℝ) y := by
  intro y hy
  rw [pn_apply] at h
  have h1 := (mul_eq_zero.1 h).resolve_left (inv_ne_zero (hpos P).ne')
  have h2 := eq_zero_of_C2 h1 α y hy
  rw [map_sub, map_sub] at h2
  have h3 : (pa α (lv P L x.lev φ) : E3 → ℝ) y - (pa α (lv P L x.lev ψ) : E3 → ℝ) y = 0 := h2
  linarith

lemma qI_loc {x : Blk} {φ ψ : Sm} (h : pn P L x (φ - ψ) = 0) (α : Fin 3 → ℕ) :
    qI x (pa α ∘ₗ lv P L x.lev) φ = qI x (pa α ∘ₗ lv P L x.lev) ψ := by
  refine setIntegral_congr_fun (cb_meas x) fun y hy => ?_
  have := lv_eq P L h α y (cb_sub_cube hy)
  change (pa α (lv P L x.lev φ) : E3 → ℝ) y ^ 2 = (pa α (lv P L x.lev ψ) : E3 → ℝ) y ^ 2
  rw [this]

/-- 具体的场空间，抽象接口 `Fld`。 -/
noncomputable def fld (hL : Odd L) : Fld Sm L where
  p := pn P L
  p_up x φ := by
    rw [pn_apply, pn_apply]
    exact mul_le_mul_of_nonneg_left (C2_up P L hL x φ) (inv_nonneg.2 (hpos P).le)
  Q x φ := P.κ * ∑ α ∈ (mi P.σ).filter (fun α => α ≠ 0), qI x (pa α ∘ₗ lv P L x.lev) φ
  A x φ := P.α₀ * qI x (lv P L x.lev) φ
  Q_nonneg x φ := mul_nonneg P.κ0 (Finset.sum_nonneg fun _ _ => qI_nonneg _ _ _)
  A_nonneg x φ := mul_nonneg P.α0 (qI_nonneg _ _ _)
  Q_cvx x := by
    have h1 : ∀ s : Finset (Fin 3 → ℕ), ConvexOn ℝ univ fun φ => ∑ α ∈ s, qI x (pa α ∘ₗ lv P L x.lev) φ := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (qI_cvx x _).add ih
    exact (h1 _).smul P.κ0
  A_cvx x := (qI_cvx x _).smul P.α0
  Q_loc x φ ψ h := by
    change P.κ * _ = P.κ * _
    rw [Finset.sum_congr rfl fun α _ => qI_loc P L h α]
  A_loc x φ ψ h := by
    have h1 := qI_loc P L h 0
    have h2 : (pa 0 ∘ₗ lv P L x.lev) = lv P L x.lev := by ext φ y; simp [pa_zero]
    rw [h2] at h1
    change P.α₀ * _ = P.α₀ * _
    rw [h1]
  Q_meas x := measurable_const.mul (Finset.measurable_sum _ fun α _ => qI_meas x ((pa_meas α).comp (scl_meas _ _)))
  A_meas x := measurable_const.mul (qI_meas x (scl_meas _ _))

/-! ### `FSp` 与 `Crd` -/

/-- 求值。 -/
def evl (y : E3) : Sm →ₗ[ℝ] ℝ where
  toFun φ := (φ : E3 → ℝ) y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pd_lv (j : ℕ) (ν : Fin 3) (φ : Sm) (y : E3) : (pd ν (lv P L j φ) : E3 → ℝ) y =
    (L : ℝ) ^ ((j : ℝ) * P.dφ) * (L : ℝ) ^ j * (pd ν φ : E3 → ℝ) ((L : ℝ) ^ j • y) := by
  rw [lv, pd_scl, scl_apply]

/-- 方体中两点的差由一阶导数控制（`|·|_∞`）。 -/
lemma C2_lip {a : Fin 3 → ℤ} (φ : Sm) {y z : E3} (hy : y ∈ cube a) (hz : z ∈ cube a) :
    |(φ : E3 → ℝ) y - (φ : E3 → ℝ) z| ≤ 3 * C2 a φ * ‖y - z‖ := by
  have h1 : ∀ x ∈ cube a, ‖fderiv ℝ (φ : E3 → ℝ) x‖ ≤ 3 * C2 a φ := fun x hx => by
    have h0 : 0 ≤ C2 a φ := apply_nonneg _ _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h2 : v = ∑ ν, v ν • (Pi.single ν (1 : ℝ) : E3) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ ν ∈ Finset.univ, ‖fderiv ℝ (φ : E3 → ℝ) x (v ν • (Pi.single ν (1 : ℝ) : E3))‖ ≤ C2 a φ * ‖v‖ := by
      intro ν _
      rw [map_smul, norm_smul, mul_comm]
      refine mul_le_mul ?_ (norm_le_pi_norm v ν) (norm_nonneg _) h0
      have h4 := le_C2 φ (α := Pi.single ν 1) (by fin_cases ν <;> simp) hx
      rwa [pa_single] at h4
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring
  have := (cube_convex a).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => sm_diff φ x) h1 hz hy
  rwa [Real.norm_eq_abs] at this

/-- 接触的两个方体之间有一个公共点，到两点的距离都不超过两点的距离。 -/
lemma mid_pt {a a' : Fin 3 → ℤ} (h : ∀ k, |a k - a' k| ≤ 1) {y y' : E3} (hy : y ∈ cube a) (hy' : y' ∈ cube a') :
    ∃ z ∈ cube a ∩ cube a', ‖y - z‖ ≤ ‖y - y'‖ ∧ ‖z - y'‖ ≤ ‖y - y'‖ := by
  rw [mem_cube] at hy hy'
  have key : ∀ k, ∃ t : ℝ, |t - a k| ≤ 1 / 2 ∧ |t - a' k| ≤ 1 / 2 ∧ |y k - t| ≤ |y k - y' k| ∧
      |t - y' k| ≤ |y k - y' k| := by
    intro k
    have h1 := abs_le.1 (hy k)
    have h2 := abs_le.1 (hy' k)
    have h3 : |(a k : ℝ) - a' k| ≤ 1 := by exact_mod_cast h k
    have h4 : a k = a' k ∨ a k = a' k + 1 ∨ a k = a' k - 1 := by
      have := abs_le.1 (h k); omega
    rcases h4 with e | e | e
    · refine ⟨y k, hy k, by rw [← e]; exact hy k, by simp, le_rfl⟩
    · have e' : (a k : ℝ) = a' k + 1 := by rw [e]; push_cast; ring
      refine ⟨a' k + 1 / 2, by rw [e', abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith,
        ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith [h1.1]), abs_of_nonneg (by linarith [h1.1, h2.2])]; linarith [h2.2]
      · rw [abs_of_nonneg (by linarith [h2.2]), abs_of_nonneg (by linarith [h1.1, h2.2])]; linarith [h1.1]
    · have e' : (a k : ℝ) = a' k - 1 := by rw [e]; push_cast; ring
      refine ⟨a' k - 1 / 2, by rw [e', abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith,
        ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith [h1.2]), abs_of_nonpos (by linarith [h1.2, h2.1])]; linarith [h2.1]
      · rw [abs_of_nonpos (by linarith [h2.1]), abs_of_nonpos (by linarith [h1.2, h2.1])]; linarith [h1.2]
  choose z hz1 hz2 hz3 hz4 using key
  refine ⟨z, ⟨mem_cube.2 hz1, mem_cube.2 hz2⟩, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    exact (hz3 k).trans (norm_le_pi_norm (y - y') k)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    exact (hz4 k).trans (norm_le_pi_norm (y - y') k)

/-- 接口 `FSp`。 -/
noncomputable def fsp (hL : Odd L) : FSp (fld P L hL) where
  h := P.h
  h_pos := hpos P
  dφ := P.dφ
  ev := evl
  dv ν y := evl y ∘ₗ pd ν
  ev_meas := joint_meas
  dv_meas ν := joint_meas.comp (((pd_meas ν).comp measurable_fst).prodMk measurable_snd)
  ev_le x y hy φ := by
    have h1 := le_C2 (lv P L x.lev φ) (α := 0) (by simp) (cb_sub_cube hy)
    rw [pa_zero, lv_apply] at h1
    change _ ≤ P.h * pn P L x φ
    rw [pn_apply, mul_inv_cancel_left₀ (hpos P).ne']
    exact h1
  dv_le x y ν hy φ := by
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL.pos
    have h1 := le_C2 (lv P L x.lev φ) (α := Pi.single ν 1) (by fin_cases ν <;> simp) (cb_sub_cube hy)
    rw [pa_single, pd_lv] at h1
    change _ ≤ P.h * pn P L x φ
    rw [pn_apply, mul_inv_cancel_left₀ (hpos P).ne', mul_add, mul_one, Real.rpow_add hL', Real.rpow_natCast]
    exact h1
  lip x x' y y' hlev ht hy hy' φ := by
    have hL0 : 0 < L := hL.pos
    obtain ⟨j, a⟩ := x
    obtain ⟨j', a'⟩ := x'
    obtain rfl : j = j' := hlev
    have h1 := (tch_same hL0 j a a').1 ht
    obtain ⟨z, ⟨hz1, hz2⟩, hz3, hz4⟩ := mid_pt (a := a) (a' := a') h1 (cb_sub_cube hy) (cb_sub_cube hy')
    have h2 := C2_lip (lv P L j φ) (cb_sub_cube hy) hz1
    have h3 := C2_lip (lv P L j φ) hz2 (cb_sub_cube hy')
    change |(L : ℝ) ^ ((j : ℝ) * P.dφ) * ((φ : E3 → ℝ) ((L : ℝ) ^ j • y) - (φ : E3 → ℝ) ((L : ℝ) ^ j • y'))| ≤
      6 * P.h * ‖y - y'‖ * (pn P L ⟨j, a⟩ φ + pn P L ⟨j, a'⟩ φ)
    have e1 : (L : ℝ) ^ ((j : ℝ) * P.dφ) * ((φ : E3 → ℝ) ((L : ℝ) ^ j • y) - (φ : E3 → ℝ) ((L : ℝ) ^ j • y')) =
        ((lv P L j φ : E3 → ℝ) y - (lv P L j φ : E3 → ℝ) z) + ((lv P L j φ : E3 → ℝ) z - (lv P L j φ : E3 → ℝ) y') := by
      simp only [lv_apply]; ring
    rw [e1, pn_apply, pn_apply]
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    have hh := hpos P
    have p1 : 0 ≤ C2 a (lv P L j φ) := apply_nonneg _ _
    have p2 : 0 ≤ C2 a' (lv P L j φ) := apply_nonneg _ _
    have hn := norm_nonneg (y - y')
    have e2 : 6 * P.h * ‖y - y'‖ * (P.h⁻¹ * C2 a (lv P L j φ) + P.h⁻¹ * C2 a' (lv P L j φ)) =
        6 * ‖y - y'‖ * (C2 a (lv P L j φ) + C2 a' (lv P L j φ)) := by field_simp
    change _ ≤ 6 * P.h * ‖y - y'‖ * (P.h⁻¹ * C2 a (lv P L j φ) + P.h⁻¹ * C2 a' (lv P L j φ))
    rw [e2]
    have q1 := mul_le_mul_of_nonneg_left hz3 (by positivity : 0 ≤ 3 * C2 a (lv P L j φ))
    have q2 := mul_le_mul_of_nonneg_left hz4 (by positivity : 0 ≤ 3 * C2 a' (lv P L j φ))
    have q3 : 0 ≤ ‖y - y'‖ * (C2 a (lv P L j φ) + C2 a' (lv P L j φ)) := by positivity
    change 3 * C2 a (lv P L j φ) * ‖y - z‖ + 3 * C2 a' (lv P L j φ) * ‖z - y'‖ ≤ _
    nlinarith
  Q_hom x t φ := by
    change P.κ * _ = t ^ 2 * (P.κ * _)
    rw [Finset.sum_congr rfl fun α _ => qI_smul x (pa α ∘ₗ lv P L x.lev) t φ, ← Finset.mul_sum]; ring

/-- 常数场。 -/
def cst (c : ℝ) : Sm := ⟨fun _ => c, show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : E3 => c) from contDiff_const⟩

/-- 坐标场 `y_ν - c`。 -/
def crdF (ν : Fin 3) (c : ℝ) : Sm := ⟨fun y => y ν - c,
  show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E3 => y ν - c) from (contDiff_apply ℝ ℝ ν).sub contDiff_const⟩

lemma pd_cst (ν : Fin 3) (c : ℝ) : pd ν (cst c) = 0 := by
  ext y; rw [pd_apply]; change fderiv ℝ (fun _ : E3 => c) y _ = 0; simp

lemma pd_crd (ν ν' : Fin 3) (c : ℝ) : pd ν (crdF ν' c) = cst (if ν = ν' then 1 else 0) := by
  ext y
  rw [pd_apply]
  have h1 : HasFDerivAt (fun y : E3 => y ν' - c) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) ν') y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) ν').hasFDerivAt.sub_const c
  change fderiv ℝ (fun y : E3 => y ν' - c) y _ = if ν = ν' then 1 else 0
  rw [h1.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp only [eq_comm]

lemma pdpow_cst (ν : Fin 3) (n : ℕ) (c : ℝ) : ∃ c', |c'| ≤ |c| ∧ ((pd ν : Module.End ℝ Sm) ^ n) (cst c) = cst c' := by
  cases n with
  | zero => exact ⟨c, le_rfl, by simp⟩
  | succ n => exact ⟨0, by simp, by
      rw [pow_succ, Module.End.mul_apply, pd_cst, map_zero]; ext y; rfl⟩

lemma pa_cst (α : Fin 3 → ℕ) (c : ℝ) : ∃ c', |c'| ≤ |c| ∧ pa α (cst c) = cst c' := by
  obtain ⟨c₂, h2, e2⟩ := pdpow_cst 2 (α 2) c
  obtain ⟨c₁, h1, e1⟩ := pdpow_cst 1 (α 1) c₂
  obtain ⟨c₀, h0, e0⟩ := pdpow_cst 0 (α 0) c₁
  exact ⟨c₀, h0.trans (h1.trans h2), by rw [pa, Module.End.mul_apply, Module.End.mul_apply, e2, e1, e0]⟩

lemma C2_cst (a : Fin 3 → ℤ) (c : ℝ) : C2 a (cst c) ≤ |c| := by
  refine C2_le _ (abs_nonneg _) fun α _ y _ => ?_
  obtain ⟨c', h, e⟩ := pa_cst α c
  rw [e]; exact h

/-- 坐标场的各阶导数是坐标场自己，或 `≤ 1` 的常数。 -/
lemma pdpow_crd (ν ν' : Fin 3) (n : ℕ) (c : ℝ) : ((pd ν : Module.End ℝ Sm) ^ n) (crdF ν' c) = crdF ν' c ∨
    ∃ c', |c'| ≤ 1 ∧ ((pd ν : Module.End ℝ Sm) ^ n) (crdF ν' c) = cst c' := by
  cases n with
  | zero => left; simp
  | succ n =>
    right
    rw [pow_succ, Module.End.mul_apply, pd_crd]
    obtain ⟨c', h, e⟩ := pdpow_cst ν n (if ν = ν' then 1 else 0)
    exact ⟨c', h.trans (by split_ifs <;> simp), e⟩

lemma pa_crd (α : Fin 3 → ℕ) (ν' : Fin 3) (c : ℝ) : pa α (crdF ν' c) = crdF ν' c ∨
    ∃ c', |c'| ≤ 1 ∧ pa α (crdF ν' c) = cst c' := by
  have key : ∀ (ν : Fin 3) (n : ℕ) (f : Sm), (f = crdF ν' c ∨ ∃ c', |c'| ≤ 1 ∧ f = cst c') →
      (((pd ν : Module.End ℝ Sm) ^ n) f = crdF ν' c ∨ ∃ c', |c'| ≤ 1 ∧ ((pd ν : Module.End ℝ Sm) ^ n) f = cst c') := by
    rintro ν n f (rfl | ⟨c', h, rfl⟩)
    · exact pdpow_crd ν ν' n c
    · obtain ⟨c'', h'', e⟩ := pdpow_cst ν n c'
      exact Or.inr ⟨c'', h''.trans h, e⟩
  rw [pa, Module.End.mul_apply, Module.End.mul_apply]
  exact key 0 _ _ (key 1 _ _ (key 2 _ _ (Or.inl rfl)))

lemma lv_zero (φ : Sm) : lv P L 0 φ = φ := by
  ext y; rw [lv_apply]; simp

open Classical in
/-- 接口 `Crd`：常数场与坐标场。 -/
noncomputable def crd (hL : Odd L) : Crd (fsp P L hL) where
  one := cst 1
  xc X ν := crdF ν (bar X ν)
  one_ev _ := rfl
  xc_ev _ _ _ _ _ _ _ _ := rfl
  one_le x hx := by
    change pn P L x _ ≤ _
    rw [pn_apply, hx, lv_zero, inv_mul_le_iff₀ (hpos P)]
    have := C2_cst x.pos 1
    rw [abs_one] at this
    linarith [P.h16]
  xc_le X hX h8 x hx ν := by
    have hL0 : 0 < L := hL.pos
    change pn P L x _ ≤ _
    have hlev : x.lev = 0 := hX.2 x hx
    rw [pn_apply, hlev, lv_zero, inv_mul_le_iff₀ (hpos P)]
    refine (C2_le _ (by norm_num : (0 : ℝ) ≤ 15) fun α _ y hy => ?_).trans (by linarith [P.h16])
    rcases pa_crd α ν (bar X ν) with e | ⟨c', h, e⟩
    · rw [e]
      change |y ν - bar X ν| ≤ 15
      have h1 := mem_cube.1 hy ν
      have hc0 : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
      have h2 : |(x.pos ν : ℝ) - bar X ν| ≤ 14 := by
        have h3 : (x.pos ν : ℝ) - bar X ν = (∑ z ∈ X, ((x.pos ν : ℝ) - z.pos ν)) / X.card := by
          rw [bar, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp
        rw [h3, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun z hz => ?_).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]))
        have h4 : ∀ l ∈ X, l.lev = 0 := hX.2
        have h5 := small_near hL0 hX.1 h8 h4 hx hz ν
        rw [abs_sub_comm] at h5
        exact_mod_cast h5
      have := abs_sub_le (y ν) (x.pos ν) (bar X ν)
      linarith
    · rw [e]; exact h.trans (by norm_num)

end FC

end Flow

end ConformalPhi4
