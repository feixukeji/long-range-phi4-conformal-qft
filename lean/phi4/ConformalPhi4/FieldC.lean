/-
具体的场空间（L8）：`𝔽 = C^∞(ℝ³)`，σ 代数由求值生成；第 `j` 层的块上取 `L^{jΔ} φ(L^j ·)` 的 `C²` 范数、
Sobolev 调节子（`1 ≤ |α| ≤ σ`）与 `L²` 项。验证它满足抽象接口 `Fld`、`FSp`、`Crd`。

文稿的 `Fld(X)` 由 `X` 上分块 `W^{σ,2}`、粘合到二阶的函数组成，是为了完备性；本文不用完备性（引理 8.1 用打靶法），
涨落场与外场都是光滑的，所以这里取整个空间上的光滑函数。上确界取遍较小的一类场，[2] 的估计照旧成立。
-/
import ConformalPhi4.OneStep
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

open MeasureTheory Filter Topology Set
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice

/-- 光滑场。 -/
def Sm : Submodule ℝ (E3 → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ}
  add_mem' h h' := by rw [mem_ofPred_eq] at *; exact h.add h'
  zero_mem' := by rw [mem_ofPred_eq]; exact contDiff_const
  smul_mem' c _ h := by rw [mem_ofPred_eq] at *; exact contDiff_const.smul h

variable {φ ψ : Sm}

lemma sm (φ : Sm) : ContDiff ℝ ∞ (φ : E3 → ℝ) := φ.2
lemma sm_cont (φ : Sm) : Continuous (φ : E3 → ℝ) := (sm φ).continuous
lemma sm_diff (φ : Sm) : Differentiable ℝ (φ : E3 → ℝ) := (sm φ).differentiable (by simp)

/-- `∂_ν`。 -/
noncomputable def pd (ν : Fin 3) : Sm →ₗ[ℝ] Sm where
  toFun φ := ⟨fun y => fderiv ℝ (φ : E3 → ℝ) y (Pi.single ν 1),
    ((sm φ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' φ ψ := by
    ext y
    change fderiv ℝ ((φ : E3 → ℝ) + (ψ : E3 → ℝ)) y _ = fderiv ℝ (φ : E3 → ℝ) y _ + fderiv ℝ (ψ : E3 → ℝ) y _
    rw [fderiv_add (sm_diff φ y) (sm_diff ψ y)]; rfl
  map_smul' c φ := by
    ext y
    change fderiv ℝ (c • (φ : E3 → ℝ)) y _ = c • fderiv ℝ (φ : E3 → ℝ) y _
    rw [fderiv_const_smul (sm_diff φ y)]; rfl

lemma pd_apply (ν : Fin 3) (φ : Sm) (y : E3) : (pd ν φ : E3 → ℝ) y = fderiv ℝ (φ : E3 → ℝ) y (Pi.single ν 1) := rfl

/-- `c φ(l ·)`。 -/
noncomputable def scl (c l : ℝ) : Sm →ₗ[ℝ] Sm where
  toFun φ := ⟨fun y => c * (φ : E3 → ℝ) (l • y), contDiff_const.mul ((sm φ).comp (contDiff_const_smul l))⟩
  map_add' φ ψ := by ext y; change c * (_ + _) = c * _ + c * _; ring
  map_smul' a φ := by ext y; change c * (a * _) = a * (c * _); ring

@[simp] lemma scl_apply (c l : ℝ) (φ : Sm) (y : E3) : (scl c l φ : E3 → ℝ) y = c * (φ : E3 → ℝ) (l • y) := rfl

lemma pd_scl (ν : Fin 3) (c l : ℝ) (φ : Sm) : pd ν (scl c l φ) = scl (c * l) l (pd ν φ) := by
  ext y
  rw [pd_apply, scl_apply, pd_apply]
  have h1 : HasFDerivAt (fun y : E3 => l • y) (l • ContinuousLinearMap.id ℝ E3) y := (hasFDerivAt_id y).const_smul l
  have h2 : HasFDerivAt (fun y => c * (φ : E3 → ℝ) (l • y))
      (c • (fderiv ℝ (φ : E3 → ℝ) (l • y)).comp (l • ContinuousLinearMap.id ℝ E3)) y :=
    ((sm_diff φ (l • y)).hasFDerivAt.comp y h1).const_mul c
  change fderiv ℝ (fun y => c * (φ : E3 → ℝ) (l • y)) y _ = _
  rw [h2.fderiv]
  simp; ring

/-- `∂^α`。 -/
noncomputable def pa (α : Fin 3 → ℕ) : Module.End ℝ Sm := pd 0 ^ α 0 * pd 1 ^ α 1 * pd 2 ^ α 2

lemma pdpow_scl (ν : Fin 3) (n : ℕ) (c l : ℝ) (φ : Sm) :
    ((pd ν : Module.End ℝ Sm) ^ n) (scl c l φ) = scl (c * l ^ n) l (((pd ν : Module.End ℝ Sm) ^ n) φ) := by
  induction n generalizing c φ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, pd_scl, ih]
    congr 2; ring

lemma pa_scl (α : Fin 3 → ℕ) (c l : ℝ) (φ : Sm) : pa α (scl c l φ) = scl (c * l ^ (α 0 + α 1 + α 2)) l (pa α φ) := by
  simp only [pa, Module.End.mul_apply, pdpow_scl]
  congr 2; ring

lemma pa_zero (φ : Sm) : pa 0 φ = φ := by simp [pa]

lemma pa_single (ν : Fin 3) (φ : Sm) : pa (Pi.single ν 1) φ = pd ν φ := by
  fin_cases ν <;> simp [pa, Module.End.mul_apply]

/-- 在开集上为零，则各阶导数在其上为零。 -/
lemma pd_loc {U : Set E3} (hU : IsOpen U) (ν : Fin 3) (h : ∀ y ∈ U, (φ : E3 → ℝ) y = 0) :
    ∀ y ∈ U, (pd ν φ : E3 → ℝ) y = 0 := fun y hy => by
  have h1 : (φ : E3 → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [hU.mem_nhds hy] with z hz using h z hz
  rw [pd_apply, h1.fderiv_eq]; simp

lemma pdpow_loc {U : Set E3} (hU : IsOpen U) (ν : Fin 3) (n : ℕ) (h : ∀ y ∈ U, (φ : E3 → ℝ) y = 0) :
    ∀ y ∈ U, (((pd ν : Module.End ℝ Sm) ^ n) φ : E3 → ℝ) y = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact pd_loc hU ν ih

lemma pa_loc {U : Set E3} (hU : IsOpen U) (α : Fin 3 → ℕ) (h : ∀ y ∈ U, (φ : E3 → ℝ) y = 0) :
    ∀ y ∈ U, (pa α φ : E3 → ℝ) y = 0 := by
  rw [pa, Module.End.mul_apply, Module.End.mul_apply]
  exact pdpow_loc hU 0 _ (pdpow_loc hU 1 _ (pdpow_loc hU 2 _ h))

/-! ### 可测性 -/

lemma ev_meas_at (y : E3) : Measurable fun φ : Sm => (φ : E3 → ℝ) y :=
  (measurable_pi_apply y).comp measurable_subtype_coe

lemma meas_iff {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Sm} : Measurable f ↔ ∀ y, Measurable fun z => (f z : E3 → ℝ) y :=
  ⟨fun h y => (ev_meas_at y).comp h, fun h => Measurable.subtype_mk (measurable_pi_lambda _ h)⟩

instance : MeasurableAdd₂ Sm := ⟨meas_iff.2 fun y =>
  ((ev_meas_at y).comp measurable_fst).add ((ev_meas_at y).comp measurable_snd)⟩

instance : MeasurableSMul₂ ℝ Sm := ⟨meas_iff.2 fun y => measurable_fst.mul ((ev_meas_at y).comp measurable_snd)⟩

instance : MeasurableNeg Sm := ⟨meas_iff.2 fun y => (ev_meas_at y).neg⟩

lemma pd_meas (ν : Fin 3) : Measurable (pd ν) := by
  refine meas_iff.2 fun y => ?_
  have h1 : ∀ φ : Sm, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((φ : E3 → ℝ) (y + (1 / ((n : ℝ) + 1)) • Pi.single ν 1) -
      (φ : E3 → ℝ) y)) atTop (𝓝 ((pd ν φ : E3 → ℝ) y)) := by
    intro φ
    have h2 := (sm_diff φ y).hasFDerivAt.hasLineDerivAt (Pi.single ν (1 : ℝ))
    have h3 := hasLineDerivAt_iff_tendsto_slope_zero.1 h2
    have h4 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact this.ne'⟩
    refine (h3.comp h4).congr fun n => ?_
    simp only [Function.comp, smul_eq_mul, one_div, inv_inv]
  exact measurable_of_tendsto_metrizable (fun n => measurable_const.mul ((ev_meas_at _).sub (ev_meas_at _)))
    (tendsto_pi_nhds.2 h1)

lemma pdpow_meas (ν : Fin 3) (n : ℕ) : Measurable ((pd ν : Module.End ℝ Sm) ^ n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have : ⇑((pd ν : Module.End ℝ Sm) ^ (n + 1)) = fun φ => ((pd ν : Module.End ℝ Sm) ^ n) (pd ν φ) := by
      funext φ; rw [pow_succ, Module.End.mul_apply]
    rw [this]; exact ih.comp (pd_meas ν)

lemma pa_meas (α : Fin 3 → ℕ) : Measurable (pa α) := by
  have : ⇑(pa α) = fun φ => ((pd 0 : Module.End ℝ Sm) ^ α 0) (((pd 1 : Module.End ℝ Sm) ^ α 1)
      (((pd 2 : Module.End ℝ Sm) ^ α 2) φ)) := by
    funext φ; rw [pa, Module.End.mul_apply, Module.End.mul_apply]
  rw [this]; exact (pdpow_meas 0 _).comp ((pdpow_meas 1 _).comp (pdpow_meas 2 _))

lemma scl_meas (c l : ℝ) : Measurable (scl c l) := meas_iff.2 fun y => measurable_const.mul (ev_meas_at _)

/-- `(φ, y) ↦ φ(y)` 联合可测。 -/
lemma joint_meas : Measurable fun q : Sm × E3 => (q.1 : E3 → ℝ) q.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (y : E3) (φ : Sm) => (φ : E3 → ℝ) y)
    (fun φ => sm_cont φ) ev_meas_at
  exact h.comp measurable_swap

end FC

end Flow

end ConformalPhi4
