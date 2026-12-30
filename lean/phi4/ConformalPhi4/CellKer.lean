/-
§15.2：各层白噪声的核。

`𝗀`、`ρ` 光滑、紧支、偶。`S τ = τ^{-Δ-2} ρ * 𝗀(·/τ)`。第 `i` 层、位置 `a` 的胞腔是 `T_i × Q_{i,a}`，
`T_0 = (0, L]`，`T_i = (L^i, L^{i+1}]`，`Q_{i,a}` 是边长 `L^i` 的半开方体。胞腔的核是
`x ↦ 1_{T × Q}(τ, y) S τ (x - y) ∈ L²(ℝ × ℝ³)`。

* `cell_bd`：(15.1)：`‖∂^l k_c(x)‖ ≤ C_l L^{-i(Δ+|l|)}`，`C_l` 只依赖 `L`、`ρ`、`𝗀`。
-/
import ConformalPhi4.L2Ker
import ConformalPhi4.SmConv
import ConformalPhi4.Tiling
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice

/-- 平移 `φ(· - y)`。 -/
noncomputable def shf (y : E3) : Sm →ₗ[ℝ] Sm where
  toFun φ := ⟨fun x => (φ : E3 → ℝ) (x - y), (sm φ).comp (contDiff_id.sub contDiff_const)⟩
  map_add' φ ψ := rfl
  map_smul' c φ := rfl

@[simp] lemma shf_apply (y : E3) (φ : Sm) (x : E3) : (shf y φ : E3 → ℝ) x = (φ : E3 → ℝ) (x - y) := rfl

lemma pd_shf (ν : Fin 3) (y : E3) (φ : Sm) : pd ν (shf y φ) = shf y (pd ν φ) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [pd_apply, shf_apply, pd_apply]
  have h1 : HasFDerivAt (fun x => x - y) (ContinuousLinearMap.id ℝ E3) x := (hasFDerivAt_id x).sub_const y
  have h2 := (sm_diff φ (x - y)).hasFDerivAt.comp x h1
  rw [ContinuousLinearMap.comp_id] at h2
  show fderiv ℝ ((φ : E3 → ℝ) ∘ fun x => x - y) x _ = _
  rw [h2.fderiv]

lemma pw_shf (l : List (Fin 3)) (y : E3) (φ : Sm) : pw l (shf y φ) = shf y (pw l φ) := by
  induction l with
  | nil => rfl
  | cons ν l ih => rw [pw_cons, ih, pd_shf, pw_cons]

lemma pw_scl (l : List (Fin 3)) (c s : ℝ) (φ : Sm) : pw l (scl c s φ) = scl (c * s ^ l.length) s (pw l φ) := by
  induction l with
  | nil => simp
  | cons ν l ih => rw [pw_cons, ih, pd_scl, pw_cons, List.length_cons, pow_succ, mul_assoc]

/-- 核的数据。 -/
structure CD where
  ρ : Sm
  g : Sm
  Δ : ℝ
  ρs : ∀ x : E3, 1 / 16 < ‖x‖ → (ρ : E3 → ℝ) x = 0
  gs : ∀ x : E3, 1 / 4 < ‖x‖ → (g : E3 → ℝ) x = 0
  ρe : ∀ x : E3, (ρ : E3 → ℝ) (-x) = (ρ : E3 → ℝ) x
  ge : ∀ x : E3, (g : E3 → ℝ) (-x) = (g : E3 → ℝ) x
  ρ1 : ∫ x : E3, (ρ : E3 → ℝ) x = 1
  g0 : ∀ x : E3, 0 ≤ (g : E3 → ℝ) x
  g1 : 0 < ∫ x : E3, (g : E3 → ℝ) x
  hΔ : 1 / 2 < Δ
  hΔ' : Δ < 3 / 2

namespace CD

variable (D : CD)

lemma ρc : Cs D.ρ := HasCompactSupport.intro (isCompact_closedBall (0 : E3) (1 / 16)) fun x hx => D.ρs x (by
  rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)

lemma gc : Cs D.g := HasCompactSupport.intro (isCompact_closedBall (0 : E3) (1 / 4)) fun x hx => D.gs x (by
  rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)

/-- `𝗀(·/τ)`。 -/
noncomputable def gt (τ : ℝ) : Sm := scl 1 τ⁻¹ D.g

/-- `S τ = τ^{-Δ-2} ρ * 𝗀(·/τ)`。 -/
noncomputable def S (τ : ℝ) : Sm := τ ^ (-D.Δ - 2) • cvl D.ρ (D.gt τ)

lemma gt_cpt {τ : ℝ} (hτ : 0 < τ) : Cs (D.gt τ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) (τ / 4)) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    show 1 * (D.g : E3 → ℝ) (τ⁻¹ • x) = 0
    rw [D.gs, mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le), lt_inv_mul_iff₀ hτ]; linarith

lemma pw_S (l : List (Fin 3)) (τ : ℝ) (x : E3) :
    (pw l (D.S τ) : E3 → ℝ) x = τ ^ (-D.Δ - 2) * ∫ z, (pw l D.ρ : E3 → ℝ) z * (D.g : E3 → ℝ) (τ⁻¹ • (x - z)) := by
  rw [S, map_smul, pw_cvl_left D.ρc]
  show τ ^ (-D.Δ - 2) * (cvl (pw l D.ρ) (D.gt τ) : E3 → ℝ) x = _
  rw [cvl_apply (pw_cpt D.ρc l)]
  simp [gt]

/-- 支集。 -/
lemma S_supp {τ : ℝ} (hτ : 0 < τ) {x : E3} (hx : τ / 4 + 1 / 16 < ‖x‖) (l : List (Fin 3)) : (pw l (D.S τ) : E3 → ℝ) x = 0 := by
  have h0 : ∀ y ∈ {y : E3 | τ / 4 + 1 / 16 < ‖y‖}, (D.S τ : E3 → ℝ) y = 0 := fun y hy => by
    have h1 := D.pw_S [] τ y
    rw [pw_nil] at h1
    rw [h1]
    have : ∀ z, (pw [] D.ρ : E3 → ℝ) z * (D.g : E3 → ℝ) (τ⁻¹ • (y - z)) = 0 := fun z => by
      by_cases hz : 1 / 16 < ‖z‖
      · rw [pw_nil, D.ρs z hz, zero_mul]
      · rw [D.gs, mul_zero]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ.le), lt_inv_mul_iff₀ hτ]
        have h2 := norm_sub_norm_le y z
        have h3 : τ / 4 + 1 / 16 < ‖y‖ := hy
        push Not at hz; linarith
    simp only [this, integral_zero, mul_zero]
  have hU : IsOpen {y : E3 | τ / 4 + 1 / 16 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  induction l generalizing x with
  | nil => exact h0 x hx
  | cons ν l ih => exact pd_loc hU ν (fun y hy => ih hy) x hx

/-- `∫ |f|`。 -/
noncomputable def n1 (f : Sm) : ℝ := ∫ z, |(f : E3 → ℝ) z|

lemma n1_nonneg (f : Sm) : 0 ≤ n1 f := integral_nonneg fun _ => abs_nonneg _

lemma ex_sup {f : Sm} (hf : Cs f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |(f : E3 → ℝ) x| ≤ B := by
  obtain ⟨B, hB⟩ := (sm_cont f).bounded_above_of_compact_support hf
  exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩

/-- 光滑函数绝对值的上确界。 -/
noncomputable def supAbs (f : Sm) : ℝ := ⨆ x : E3, |(f : E3 → ℝ) x|

lemma le_supAbs {f : Sm} (hf : Cs f) (x : E3) : |(f : E3 → ℝ) x| ≤ supAbs f := by
  obtain ⟨B, _, hB⟩ := ex_sup hf
  exact le_ciSup ⟨B, Set.forall_mem_range.2 hB⟩ x

lemma supAbs_nonneg {f : Sm} (hf : Cs f) : 0 ≤ supAbs f :=
  (abs_nonneg ((f : E3 → ℝ) 0)).trans (le_supAbs hf 0)

lemma supAbs_le {f : Sm} {B : ℝ} (hB : ∀ x, |(f : E3 → ℝ) x| ≤ B) : supAbs f ≤ B :=
  ciSup_le hB

/-- `sup |∂^l ρ|`。 -/
noncomputable def sρ (l : List (Fin 3)) : ℝ := supAbs (pw l D.ρ)

/-- `sup |∂^l 𝗀|`。 -/
noncomputable def sg (l : List (Fin 3)) : ℝ := supAbs (pw l D.g)

lemma sρ_nonneg (l : List (Fin 3)) : 0 ≤ D.sρ l := supAbs_nonneg (pw_cpt D.ρc l)

lemma sg_nonneg (l : List (Fin 3)) : 0 ≤ D.sg l := supAbs_nonneg (pw_cpt D.gc l)

lemma le_sρ (l : List (Fin 3)) (x : E3) : |(pw l D.ρ : E3 → ℝ) x| ≤ D.sρ l :=
  le_supAbs (pw_cpt D.ρc l) x

lemma le_sg (l : List (Fin 3)) (x : E3) : |(pw l D.g : E3 → ℝ) x| ≤ D.sg l :=
  le_supAbs (pw_cpt D.gc l) x

lemma sρ_le (l : List (Fin 3)) {B : ℝ} (hB : ∀ x, |(pw l D.ρ : E3 → ℝ) x| ≤ B) :
    D.sρ l ≤ B := supAbs_le hB

lemma sg_le (l : List (Fin 3)) {B : ℝ} (hB : ∀ x, |(pw l D.g : E3 → ℝ) x| ≤ B) :
    D.sg l ≤ B := supAbs_le hB

lemma n1_gt {τ : ℝ} (hτ : 0 < τ) : n1 (D.gt τ) = τ ^ 3 * n1 D.g := by
  have h1 := Measure.integral_comp_smul (volume : Measure E3) (fun y => |(D.g : E3 → ℝ) y|) τ⁻¹
  have h2 : Module.finrank ℝ E3 = 3 := by simp
  rw [h2, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul] at h1
  unfold n1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [gt]

/-- 导数落在 `ρ` 上。 -/
lemma S_bd0 (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) (x : E3) : |(pw l (D.S τ) : E3 → ℝ) x| ≤ D.sρ l * n1 D.g * τ ^ (1 - D.Δ) := by
  rw [S, map_smul, pw_cvl_left D.ρc]
  show |τ ^ (-D.Δ - 2) * (cvl (pw l D.ρ) (D.gt τ) : E3 → ℝ) x| ≤ _
  have h1 := cvl_bd' (pw_cpt D.ρc l) (D.gt_cpt hτ) (x := x) (D.le_sρ l)
  have h2 : ∫ z, |(D.gt τ : E3 → ℝ) z| = τ ^ 3 * n1 D.g := D.n1_gt hτ
  rw [h2] at h1
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hτ _).le).trans (le_of_eq ?_)
  have h3 : τ ^ (1 - D.Δ) = τ ^ (-D.Δ - 2) * τ ^ 3 := by
    rw [← Real.rpow_natCast τ 3, ← Real.rpow_add hτ]; congr 1; push_cast; ring
  rw [h3]; ring

/-- 导数落在 `𝗀` 上。 -/
lemma S_bd1 (l : List (Fin 3)) {τ : ℝ} (hτ : 0 < τ) (x : E3) :
    |(pw l (D.S τ) : E3 → ℝ) x| ≤ n1 D.ρ * D.sg l * τ ^ (-D.Δ - 2 - l.length) := by
  rw [S, map_smul, pw_cvl_right D.ρc]
  show |τ ^ (-D.Δ - 2) * (cvl D.ρ (pw l (D.gt τ)) : E3 → ℝ) x| ≤ _
  have h1 := cvl_bd D.ρc (h := pw l (D.gt τ)) (x := x) (B := (τ⁻¹) ^ l.length * D.sg l) fun z _ => by
    rw [gt, pw_scl, scl_apply, one_mul, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (D.le_sg l _) (by positivity)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hτ _).le).trans (le_of_eq ?_)
  have h3 : τ ^ (-D.Δ - 2 - l.length) = τ ^ (-D.Δ - 2) * τ⁻¹ ^ l.length := by
    rw [Real.rpow_sub hτ, Real.rpow_natCast, inv_pow]; rfl
  rw [h3, n1]; ring

/-! ### 胞腔 -/

/-- 层的 `τ` 的范围。 -/
def Tl (L : ℕ) (i : ℕ) : Set ℝ := if i = 0 then Ioc 0 (L : ℝ) else Ioc ((L : ℝ) ^ i) ((L : ℝ) ^ (i + 1))

/-- 半开的方体。 -/
def Qh (L : ℕ) (c : Blk) : Set E3 := Set.pi univ fun k => Ico ((L : ℝ) ^ c.lev * (c.pos k - 1 / 2)) ((L : ℝ) ^ c.lev * (c.pos k + 1 / 2))

/-- 胞腔。 -/
def cel (L : ℕ) (c : Blk) : Set (ℝ × E3) := Tl L c.lev ×ˢ Qh L c

variable {L : ℕ}

lemma Tl_meas (i : ℕ) : MeasurableSet (Tl L i) := by unfold Tl; split_ifs <;> exact measurableSet_Ioc
lemma Qh_meas (c : Blk) : MeasurableSet (Qh L c) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
lemma cel_meas (c : Blk) : MeasurableSet (cel L c) := (Tl_meas _).prod (Qh_meas _)

lemma Tl_pos (hL : 0 < L) {i : ℕ} {τ : ℝ} (h : τ ∈ Tl L i) : 0 < τ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold Tl at h; split_ifs at h
  · exact h.1
  · exact lt_trans (by positivity) h.1

lemma Tl_le (hL : 0 < L) {i : ℕ} {τ : ℝ} (h : τ ∈ Tl L i) : τ ≤ (L : ℝ) ^ (i + 1) := by
  unfold Tl at h; split_ifs at h with h0
  · rw [h0]; simpa using h.2
  · exact h.2

lemma Qh_dist {c : Blk} {y : E3} (h : y ∈ Qh L c) (k : Fin 3) : |y k - ctr L c k| ≤ (L : ℝ) ^ c.lev / 2 := by
  obtain ⟨h1, h2⟩ := h k (mem_univ k)
  simp only [ctr]; push_cast
  rw [abs_le]; constructor <;> nlinarith

lemma Qh_vol (hL : 0 < L) (c : Blk) : volume (Qh L c) = ENNReal.ofReal (((L : ℝ) ^ c.lev) ^ 3) := by
  unfold Qh
  rw [volume_pi_pi]
  have : ∀ k : Fin 3, volume (Ico ((L : ℝ) ^ c.lev * (c.pos k - 1 / 2)) ((L : ℝ) ^ c.lev * (c.pos k + 1 / 2))) = ENNReal.ofReal ((L : ℝ) ^ c.lev) := fun k => by
    rw [Real.volume_Ico]; congr 1; ring
  simp only [this]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

open Classical in
/-- 胞腔的函数族。 -/
noncomputable def Sc (L : ℕ) (c : Blk) (p : ℝ × E3) : Sm := if p ∈ cel L c then shf p.2 (D.S p.1) else 0

/-- 控制函数中的常数。 -/
noncomputable def mb (L : ℕ) (l : List (Fin 3)) (i : ℕ) (τ : ℝ) : ℝ :=
  if i = 0 then |D.sρ l * n1 D.g| * |τ| ^ (1 - D.Δ) else |n1 D.ρ * D.sg l| * ((L : ℝ) ^ i) ^ (-D.Δ - 2 - l.length)

open Classical in
/-- 控制函数。 -/
noncomputable def gl (L : ℕ) (c : Blk) (l : List (Fin 3)) (p : ℝ × E3) : ℝ := if p ∈ cel L c then D.mb L l c.lev p.1 else 0

lemma mb_nonneg (l : List (Fin 3)) (i : ℕ) (τ : ℝ) : 0 ≤ D.mb L l i τ := by unfold mb; split_ifs <;> positivity

lemma S_mb (hL : 0 < L) (l : List (Fin 3)) {i : ℕ} {τ : ℝ} (hτ : τ ∈ Tl L i) (x : E3) : |(pw l (D.S τ) : E3 → ℝ) x| ≤ D.mb L l i τ := by
  have h0 := Tl_pos hL hτ
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold mb; split_ifs with h
  · rw [abs_of_pos h0]
    exact (D.S_bd0 l h0 x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · refine (D.S_bd1 l h0 x).trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
    unfold Tl at hτ; rw [if_neg h] at hτ
    refine Real.rpow_le_rpow_of_nonpos (by positivity) hτ.1.le ?_
    have := D.hΔ; have : (0 : ℝ) ≤ l.length := by positivity
    linarith

lemma pw_S_meas (l : List (Fin 3)) (x : E3) : Measurable fun p : ℝ × E3 => (pw l (D.S p.1) : E3 → ℝ) (x - p.2) := by
  simp only [pw_S]
  refine (measurable_fst.pow_const _).mul ?_
  have h1 : Measurable fun q : (ℝ × E3) × E3 => (pw l D.ρ : E3 → ℝ) q.2 * (D.g : E3 → ℝ) (q.1.1⁻¹ • (x - q.1.2 - q.2)) := by
    have a1 := (sm_cont (pw l D.ρ)).measurable
    have a2 := (sm_cont D.g).measurable
    fun_prop
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

lemma pw_Sc (c : Blk) (l : List (Fin 3)) (p : ℝ × E3) (x : E3) :
    (pw l (D.Sc L c p) : E3 → ℝ) x = (cel L c).indicator (fun p => (pw l (D.S p.1) : E3 → ℝ) (x - p.2)) p := by
  unfold Sc
  by_cases h : p ∈ cel L c
  · rw [if_pos h, indicator_of_mem h, pw_shf, shf_apply]
  · rw [if_neg h, indicator_of_notMem h, map_zero]; rfl

lemma mb_meas (l : List (Fin 3)) (i : ℕ) : Measurable (D.mb L l i) := by
  unfold mb; split_ifs
  · fun_prop
  · exact measurable_const

/-- `∫_{T_i} mb²`。 -/
noncomputable def Mi (L : ℕ) (l : List (Fin 3)) (i : ℕ) : ℝ := ∫ τ in Tl L i, D.mb L l i τ ^ 2

lemma mb_int (hL : 0 < L) (l : List (Fin 3)) (i : ℕ) : IntegrableOn (fun τ => D.mb L l i τ ^ 2) (Tl L i) := by
  unfold mb Tl
  by_cases h : i = 0
  · simp only [if_pos h]
    have h1 : IntegrableOn (fun τ : ℝ => (|D.sρ l * n1 D.g|) ^ 2 * τ ^ (2 - 2 * D.Δ)) (Ioc 0 (L : ℝ)) := by
      have h2 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (L : ℝ)) (r := 2 - 2 * D.Δ) (by have := D.hΔ'; linarith))
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg L)).1 h2)).const_mul _
    refine h1.congr_fun (fun τ hτ => ?_) measurableSet_Ioc
    have h3 : 0 < τ := hτ.1
    show _ = (|D.sρ l * n1 D.g| * |τ| ^ (1 - D.Δ)) ^ 2
    rw [abs_of_pos h3, mul_pow, ← Real.rpow_natCast (τ ^ (1 - D.Δ)) 2, ← Real.rpow_mul h3.le]
    congr 2; push_cast; ring
  · simp only [if_neg h]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma gl_mem (hL : 0 < L) (c : Blk) (l : List (Fin 3)) : MemLp (D.gl L c l) 2 (volume : Measure (ℝ × E3)) := by
  have e : D.gl L c l = (cel L c).indicator fun p => D.mb L l c.lev p.1 := by
    funext p; unfold gl; by_cases h : p ∈ cel L c <;> simp [h]
  have hm : Measurable (D.gl L c l) := by rw [e]; exact ((D.mb_meas l _).comp measurable_fst).indicator (cel_meas c)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have e2 : (fun p => D.gl L c l p ^ 2) = (cel L c).indicator fun p => D.mb L l c.lev p.1 ^ 2 * 1 := by
    funext p; rw [e]; by_cases h : p ∈ cel L c <;> simp [h]
  rw [e2, integrable_indicator_iff (cel_meas c)]
  unfold cel
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine Integrable.mul_prod (f := fun τ => D.mb L l c.lev τ ^ 2) (g := fun _ => 1) (D.mb_int hL l c.lev) ?_
  exact integrableOn_const (by rw [Qh_vol hL]; exact ENNReal.ofReal_ne_top)

lemma dm (hL : 0 < L) (c : Blk) : Dm (volume : Measure (ℝ × E3)) (D.Sc L c) (D.gl L c) where
  meas l x := by simp only [pw_Sc]; exact (D.pw_S_meas l x).indicator (cel_meas c)
  dom l := D.gl_mem hL c l
  bd l p x := by
    rw [pw_Sc]; unfold gl
    by_cases h : p ∈ cel L c
    · rw [indicator_of_mem h, if_pos h]; exact D.S_mb hL l h.1 _
    · rw [indicator_of_notMem h, if_neg h, abs_zero]

/-- 胞腔的场的支集（半宽）。 -/
noncomputable def Rc (L : ℕ) (i : ℕ) : ℝ := (L : ℝ) ^ i / 2 + (L : ℝ) ^ (i + 1) / 4 + 1 / 16

/-- 支集所在的方体。 -/
def Bc (L : ℕ) (c : Blk) : Set E3 := Set.pi univ fun k => Icc ((ctr L c k : ℝ) - Rc L c.lev) ((ctr L c k : ℝ) + Rc L c.lev)

lemma Bc_cpt (c : Blk) : IsCompact (Bc L c) := isCompact_univ_pi fun _ => isCompact_Icc

lemma Sc_supp (hL : 0 < L) (c : Blk) (p : ℝ × E3) {x : E3} (hx : x ∉ Bc L c) : (D.Sc L c p : E3 → ℝ) x = 0 := by
  have h1 := D.pw_Sc (L := L) c [] p x
  rw [pw_nil] at h1
  rw [h1]
  by_cases h : p ∈ cel L c
  · rw [indicator_of_mem h]
    refine D.S_supp (Tl_pos hL h.1) ?_ []
    simp only [Bc, Set.mem_pi, mem_univ, true_implies, not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    have h2 := Qh_dist h.2 k
    have h3 := Tl_le hL h.1
    have h4 : Rc L c.lev < |x k - ctr L c k| := by
      rw [lt_abs]; rw [mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hk | hk
      · right; linarith
      · left; linarith
    have h5 := norm_le_pi_norm (x - p.2) k
    rw [Pi.sub_apply, Real.norm_eq_abs] at h5
    have h6 := abs_sub_le (x k) (p.2 k) (ctr L c k)
    unfold Rc at h4
    linarith
  · rw [indicator_of_notMem h]

/-- 白噪声的空间。 -/
noncomputable abbrev HW := Lp ℝ 2 (volume : Measure (ℝ × E3))

/-- **胞腔的核。** -/
noncomputable def ker (hL : 0 < L) (c : Blk) : Kr HW :=
  (D.dm hL c).ker (R := Bc L c) (Bc_cpt c) fun p _ hx => D.Sc_supp hL c p hx

/-- `C_l`。 -/
noncomputable def Ck (L : ℕ) (l : List (Fin 3)) : ℝ :=
  √(D.Mi L l 0) + |n1 D.ρ * D.sg l| * √L

lemma gl_norm (hL : 0 < L) (c : Blk) (l : List (Fin 3)) : ‖(D.gl_mem hL c l).toLp‖ ^ 2 = D.Mi L l c.lev * ((L : ℝ) ^ c.lev) ^ 3 := by
  have h0 : ‖(D.gl_mem hL c l).toLp‖ ^ 2 = ∫ p, D.gl L c l p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((D.gl_mem hL c l).coeFn_toLp.mono fun p hp => ?_)
    simp only [hp]; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [h0]
  have e2 : (fun p => D.gl L c l p ^ 2) = (cel L c).indicator fun p => D.mb L l c.lev p.1 ^ 2 * 1 := by
    funext p; unfold gl; by_cases h : p ∈ cel L c <;> simp [h]
  rw [e2, integral_indicator (cel_meas c)]
  unfold cel
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul (fun τ => D.mb L l c.lev τ ^ 2) fun _ : E3 => (1 : ℝ)]
  congr 1
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Qh_vol hL, ENNReal.toReal_ofReal (by positivity)]

/-- **(15.1)。** -/
theorem cell_bd (hL : 1 < L) (c : Blk) (l : List (Fin 3)) (x : E3) :
    ‖((D.ker (by omega : 0 < L) c).Dw l).k x‖ ≤ D.Ck L l * ((L : ℝ) ^ c.lev) ^ (-(D.Δ + l.length)) := by
  have hL0 : 0 < L := by omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  rw [ker, Dm.ker_Dw]
  refine ((D.dm hL0 c).L_norm_le l x).trans ?_
  have hM0 : 0 ≤ D.Mi L l 0 := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ D.Ck L l := by unfold Ck; positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := D.gl_norm hL0 c l
  refine le_trans (le_of_eq h1) ?_
  by_cases h : c.lev = 0
  · rw [h]; simp only [pow_zero, one_pow, mul_one, Real.one_rpow]
    calc D.Mi L l 0 = √(D.Mi L l 0) ^ 2 := (Real.sq_sqrt hM0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by unfold Ck; linarith [show 0 ≤ |n1 D.ρ * D.sg l| * √L by positivity]) 2
  · set A := |n1 D.ρ * D.sg l| with hA
    set u : ℝ := (L : ℝ) ^ c.lev with hu
    have hu0 : 0 < u := by positivity
    have h2 : D.Mi L l c.lev ≤ A ^ 2 * (u ^ (-(D.Δ + l.length))) ^ 2 * L * (u ^ 3)⁻¹ := by
      unfold Mi mb Tl
      simp only [if_neg h]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by
        rw [pow_succ]; nlinarith [show (1 : ℝ) ≤ L by exact_mod_cast hL0])]
      have h3 : u ^ (-D.Δ - 2 - l.length) = u ^ (-(D.Δ + l.length)) * (u ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]; congr 1; push_cast; ring
      rw [← hu, h3, pow_succ, ← hu]
      have h4 : (u * L - u) ≤ u * L := by linarith
      calc (u * L - u) * (A * (u ^ (-(D.Δ + l.length)) * (u ^ 2)⁻¹)) ^ 2 ≤ (u * L) * (A * (u ^ (-(D.Δ + l.length)) * (u ^ 2)⁻¹)) ^ 2 :=
            mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ = _ := by generalize u ^ (-(D.Δ + l.length)) = v; field_simp
    calc D.Mi L l c.lev * u ^ 3 ≤ A ^ 2 * (u ^ (-(D.Δ + l.length))) ^ 2 * L * (u ^ 3)⁻¹ * u ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (A * √L * u ^ (-(D.Δ + l.length))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hL'.le]; generalize u ^ (-(D.Δ + l.length)) = v; field_simp
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity)) 2
          unfold Ck; linarith [Real.sqrt_nonneg (D.Mi L l 0)]

end CD

end FC

end Flow

end ConformalPhi4
