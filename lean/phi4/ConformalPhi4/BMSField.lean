import ConformalPhi4.FieldCInst
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.PiLp

/-! B0 的逐块 Sobolev 场。弱导数用半开块上的 L² 等价类表示。
连续代表取在闭块上，因而粘合条件包括公共棱和顶点。 -/

open Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

set_option maxHeartbeats 600000

namespace ConformalPhi4.BMS

open Flow Flow.FC

abbrev MultiIndex := Fin 3 → ℕ

/-- 多重指标的阶。 -/
def order (a : MultiIndex) : ℕ := a 0 + a 1 + a 2

/-- 零阶导数的多重指标。 -/
def zeroIndex (σ : ℕ) : {a // a ∈ mi σ} := ⟨0, mem_mi.2 (by simp)⟩

/-- 块内部，按该块自身的尺度取坐标。 -/
def cubeInterior (x : Tiling.Blk) : Set E3 :=
  Set.pi univ fun k => Ioo ((x.pos k : ℝ) - 1 / 2) ((x.pos k : ℝ) + 1 / 2)

theorem cubeInterior_open (x : Tiling.Blk) : IsOpen (cubeInterior x) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem closure_cubeInterior (x : Tiling.Blk) : closure (cubeInterior x) = cube x.pos := by
  rw [cubeInterior, closure_pi_set, cube, ← pi_univ_Icc]
  exact Set.pi_congr rfl fun k _ => closure_Ioo (by linarith)

theorem cubeInterior_subset_cb (x : Tiling.Blk) : cubeInterior x ⊆ cb x := by
  intro y hy k
  have h := hy k (mem_univ k)
  exact ⟨h.1.le, h.2⟩

theorem restrict_cubeInterior (x : Tiling.Blk) :
    (volume : Measure E3).restrict (cubeInterior x) = volume.restrict (cb x) := by
  apply le_antisymm (Measure.restrict_mono (cubeInterior_subset_cb x) le_rfl)
  have hvol : (volume : Measure E3) (cubeInterior x) = 1 := by
    rw [cubeInterior, volume_pi_pi]
    simp only [Real.volume_Ioo]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [show (x.pos k : ℝ) + 1 / 2 - ((x.pos k : ℝ) - 1 / 2) = 1 by ring,
      ENNReal.ofReal_one]
  have hs : (volume : Measure E3) (cb x \ cubeInterior x) = 0 := by
    rw [measure_sdiff (cubeInterior_subset_cb x) (cubeInterior_open x).measurableSet.nullMeasurableSet,
      cb_vol, hvol, tsub_self]
    rw [hvol]
    exact ENNReal.one_ne_top
  rw [← Set.sdiff_union_of_subset (cubeInterior_subset_cb x),
    Measure.restrict_union (Set.disjoint_sdiff_left : Disjoint (cb x \ cubeInterior x) (cubeInterior x))
      (cubeInterior_open x).measurableSet, Measure.restrict_eq_zero.2 hs, zero_add]

noncomputable abbrev BlockL2 (x : Tiling.Blk) := Lp ℝ 2 ((volume : Measure E3).restrict (cb x))

private theorem memLp_smooth (x : Tiling.Blk) (φ : Sm) :
    MemLp (φ : E3 → ℝ) 2 (volume.restrict (cb x)) := by
  obtain ⟨y, _, hy⟩ := (cube_compact x.pos).exists_isMaxOn
    ⟨_, ctr_mem x.pos⟩ (sm_cont φ).norm.continuousOn
  apply MemLp.of_bound (sm_cont φ).aestronglyMeasurable ‖(φ : E3 → ℝ) y‖
  filter_upwards [ae_restrict_mem (cb_meas x)] with z hz
  exact hy (cb_sub_cube hz)

/-- 光滑函数在块上的 L² 类。 -/
noncomputable def smoothL2 (x : Tiling.Blk) : Sm →ₗ[ℝ] BlockL2 x where
  toFun φ := (memLp_smooth x φ).toLp (φ : E3 → ℝ)
  map_add' φ ψ := MemLp.toLp_add (memLp_smooth x φ) (memLp_smooth x ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (memLp_smooth x φ)

theorem smoothL2_ae (x : Tiling.Blk) (φ : Sm) :
    (smoothL2 x φ : E3 → ℝ) =ᵐ[volume.restrict (cb x)] (φ : E3 → ℝ) :=
  MemLp.coeFn_toLp (memLp_smooth x φ)

/-- 分部积分时在测试函数上逆序施加坐标导数。 -/
noncomputable def testDeriv (a : MultiIndex) : Module.End ℝ Sm :=
  pd 2 ^ a 2 * pd 1 ^ a 1 * pd 0 ^ a 0

/-- 当前导数分量和零阶分量间的弱导数恒等式。 -/
noncomputable def IsWeakJet (x : Tiling.Blk) (a : MultiIndex) (u d : BlockL2 x) : Prop :=
  ∀ ψ : Sm, tsupport (ψ : E3 → ℝ) ⊆ cubeInterior x →
    ⟪d, smoothL2 x ψ⟫_ℝ =
      (-1 : ℝ) ^ order a * ⟪u, smoothL2 x (testDeriv a ψ)⟫_ℝ

noncomputable abbrev FieldData (σ : ℕ) (X : Finset Tiling.Blk) :=
  WithLp 2 (∀ x : X, WithLp 2 ({a // a ∈ mi σ} → BlockL2 x))

abbrev Traces (X : Finset Tiling.Blk) :=
  X → {a // a ∈ mi 2} → E3 → ℝ

/-- 所有低阶导数在闭块上连续，且在闭块的任意交点粘合。 -/
noncomputable def HasTraces {σ : ℕ} {X : Finset Tiling.Blk} (hσ : 2 ≤ σ)
    (u : FieldData σ X) (t : Traces X) : Prop :=
  (∀ x a, ContinuousOn (t x a) (cube x.val.pos) ∧
    t x a =ᵐ[volume.restrict (cb x.val)]
      ((u.ofLp x).ofLp ⟨a.val, mem_mi.2 ((mem_mi.1 a.property).trans hσ)⟩ : E3 → ℝ)) ∧
  ∀ x y a z, z ∈ cube x.val.pos → z ∈ cube y.val.pos → t x a z = t y a z

/-- B0 的实场空间，赋予各块 Sobolev 范数的平方和所确定的范数。 -/
noncomputable def Field (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Tiling.Blk) :
    Submodule ℝ (FieldData σ X) where
  carrier := {u : FieldData σ X | (∀ (x : X) (a : {a // a ∈ mi σ}), IsWeakJet x.val a.val
    ((u.ofLp x).ofLp (zeroIndex σ)) ((u.ofLp x).ofLp a)) ∧ ∃ t, HasTraces hσ u t}
  zero_mem' := by
    refine ⟨fun x a ψ hψ => ?_, ⟨fun _ _ _ => 0, ?_, fun _ _ _ _ _ _ => rfl⟩⟩
    · change ⟪(0 : BlockL2 x.val), smoothL2 x.val ψ⟫_ℝ =
        (-1 : ℝ) ^ order a.val * ⟪(0 : BlockL2 x.val), smoothL2 x.val (testDeriv a.val ψ)⟫_ℝ
      rw [inner_zero_left, inner_zero_left, mul_zero]
    · intro x a
      exact ⟨continuousOn_const, (Lp.coeFn_zero ℝ 2 (volume.restrict (cb x.val))).symm⟩
  add_mem' := by
    rintro u v ⟨hu, tu, hut, hug⟩ ⟨hv, tv, hvt, hvg⟩
    refine ⟨?_, ⟨fun x a z => tu x a z + tv x a z, ?_, ?_⟩⟩
    · intro x a ψ hψ
      simp only [WithLp.ofLp_add, Pi.add_apply]
      rw [inner_add_left, inner_add_left, hu _ _ _ hψ, hv _ _ _ hψ, mul_add]
    · intro x a
      exact ⟨(hut x a).1.add (hvt x a).1,
        ((hut x a).2.add (hvt x a).2).trans (Lp.coeFn_add _ _).symm⟩
    · intro x y a z hx hy
      simpa only using congrArg₂ (· + ·) (hug x y a z hx hy) (hvg x y a z hx hy)
  smul_mem' := by
    rintro c u ⟨hu, t, ht, hg⟩
    refine ⟨?_, ⟨fun x a z => c * t x a z, ?_, ?_⟩⟩
    · intro x a ψ hψ
      simp only [WithLp.ofLp_smul, Pi.smul_apply]
      rw [real_inner_smul_left, real_inner_smul_left, hu _ _ _ hψ, mul_left_comm]
    · intro x a
      refine ⟨continuousOn_const.mul (ht x a).1, ?_⟩
      exact (((ht x a).2).const_smul c).trans (Lp.coeFn_smul _ _).symm
    · intro x y a z hx hy
      exact congrArg (c * ·) (hg x y a z hx hy)

theorem smoothL2_inner (x : Tiling.Blk) (φ ψ : Sm) :
    ⟪smoothL2 x φ, smoothL2 x ψ⟫_ℝ =
      ∫ y in cb x, (φ : E3 → ℝ) y * (ψ : E3 → ℝ) y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothL2_ae x φ, smoothL2_ae x ψ] with y hφ hψ
  simp [hφ, hψ, mul_comm]

theorem smoothL2_norm_sq (x : Tiling.Blk) (φ : Sm) :
    ‖smoothL2 x φ‖ ^ 2 = qI x LinearMap.id φ := by
  rw [← real_inner_self_eq_norm_sq, smoothL2_inner]
  simp only [qI, LinearMap.id_apply, pow_two]

private theorem pd_tsupport_subset (ν : Fin 3) (φ : Sm) :
    tsupport (pd ν φ : E3 → ℝ) ⊆ tsupport (φ : E3 → ℝ) :=
  closure_minimal (by
    intro y hy
    by_contra h
    exact hy (by rw [pd_apply, fderiv_of_notMem_tsupport ℝ h, zero_apply]))
    isClosed_closure

private theorem inner_smooth_pd (x : Tiling.Blk) (ν : Fin 3) (φ ψ : Sm)
    (hψ : tsupport (ψ : E3 → ℝ) ⊆ cubeInterior x) :
    ⟪smoothL2 x (pd ν φ), smoothL2 x ψ⟫_ℝ =
      -⟪smoothL2 x φ, smoothL2 x (pd ν ψ)⟫_ℝ := by
  have supp {f : Sm} (hf : tsupport (f : E3 → ℝ) ⊆ cubeInterior x) :
      HasCompactSupport (f : E3 → ℝ) :=
    (cube_compact x.pos).of_isClosed_subset isClosed_closure
      (hf.trans (by rw [← closure_cubeInterior]; exact subset_closure))
  have hpd := (pd_tsupport_subset ν ψ).trans hψ
  have full (f g : Sm) (hg : tsupport (g : E3 → ℝ) ⊆ cubeInterior x) :
      (∫ y in cb x, (f : E3 → ℝ) y * (g : E3 → ℝ) y) =
        ∫ y, (f : E3 → ℝ) y * (g : E3 → ℝ) y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      mul_eq_zero.mpr (Or.inr (image_eq_zero_of_notMem_tsupport
        fun h => hy (cubeInterior_subset_cb x (hg h))))
  have integrable (f g : Sm) (hg : tsupport (g : E3 → ℝ) ⊆ cubeInterior x) :
      Integrable (fun y => (f : E3 → ℝ) y * (g : E3 → ℝ) y) :=
    ((sm_cont f).mul (sm_cont g)).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (f := (f : E3 → ℝ)) (supp hg))
  rw [smoothL2_inner, smoothL2_inner, full _ _ hψ, full _ _ hpd, eq_neg_iff_add_eq_zero]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := Pi.single ν (1 : ℝ)) (integrable _ _ hψ : Integrable (fun y =>
      (pd ν φ : E3 → ℝ) y * (ψ : E3 → ℝ) y))
    (integrable _ _ hpd) (integrable _ _ hψ)
    (fun y _ => sm_diff φ y) (fun y _ => sm_diff ψ y)
  simp only [← pd_apply] at hibp
  linarith

private theorem pdpow_tsupport_subset (ν : Fin 3) (n : ℕ) (ψ : Sm) :
    tsupport (((pd ν : Module.End ℝ Sm) ^ n) ψ : E3 → ℝ) ⊆ tsupport (ψ : E3 → ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (pd_tsupport_subset _ _).trans ih

private theorem inner_smooth_pdpow (x : Tiling.Blk) (ν : Fin 3) (n : ℕ) (φ ψ : Sm)
    (hψ : tsupport (ψ : E3 → ℝ) ⊆ cubeInterior x) :
    ⟪smoothL2 x (((pd ν : Module.End ℝ Sm) ^ n) φ), smoothL2 x ψ⟫_ℝ =
      (-1 : ℝ) ^ n * ⟪smoothL2 x φ, smoothL2 x (((pd ν : Module.End ℝ Sm) ^ n) ψ)⟫_ℝ := by
  induction n generalizing ψ with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ', Module.End.mul_apply]
    rw [inner_smooth_pd _ _ _ _ hψ, ih _ ((pd_tsupport_subset ν ψ).trans hψ)]
    conv_rhs => rw [pow_succ (pd ν : Module.End ℝ Sm), Module.End.mul_apply]
    rw [pow_succ (-1 : ℝ)]
    ring

theorem smoothL2_isWeakJet (x : Tiling.Blk) (a : MultiIndex) (φ : Sm) :
    IsWeakJet x a (smoothL2 x φ) (smoothL2 x (pa a φ)) := by
  intro ψ hψ
  have h₀ := (pdpow_tsupport_subset 0 (a 0) ψ).trans hψ
  have h₁ := (pdpow_tsupport_subset 1 (a 1) (((pd 0 : Module.End ℝ Sm) ^ a 0) ψ)).trans h₀
  simp only [pa, testDeriv, Module.End.mul_apply, order]
  rw [inner_smooth_pdpow _ _ _ _ _ hψ, inner_smooth_pdpow _ _ _ _ _ h₀,
    inner_smooth_pdpow _ _ _ _ _ h₁, pow_add, pow_add, mul_assoc, mul_assoc]

/-- 将一个规范坐标系中的全空间光滑场限制到聚合物。 -/
noncomputable def restrictSmooth (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Tiling.Blk) :
    Sm →ₗ[ℝ] Field σ hσ X where
  toFun φ := ⟨WithLp.toLp 2 fun x => WithLp.toLp 2 fun a =>
    smoothL2 x.val (pa a.val φ), by
    refine ⟨?_, ⟨fun _ a => (pa a.val φ : E3 → ℝ), ?_, fun _ _ _ _ _ _ => rfl⟩⟩
    · intro x a
      change IsWeakJet x.val a.val (smoothL2 x.val (pa 0 φ)) (smoothL2 x.val (pa a.val φ))
      rw [pa_zero]
      exact smoothL2_isWeakJet _ _ _
    · intro x a
      exact ⟨(sm_cont _).continuousOn, (smoothL2_ae x.val _).symm⟩⟩
  map_add' φ ψ := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext x
    apply WithLp.ofLp_injective
    funext a
    change smoothL2 x.val (pa a.val (φ + ψ)) =
      smoothL2 x.val (pa a.val φ) + smoothL2 x.val (pa a.val ψ)
    rw [map_add, map_add]
  map_smul' c φ := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext x
    apply WithLp.ofLp_injective
    funext a
    change smoothL2 x.val (pa a.val (c • φ)) = c • smoothL2 x.val (pa a.val φ)
    rw [map_smul, map_smul]

/-- 取闭块上的连续代表。 -/
noncomputable def fieldTrace {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Tiling.Blk}
    (φ : Field σ hσ X) : Traces X := φ.property.2.choose

theorem fieldHasTraces {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Tiling.Blk}
    (φ : Field σ hσ X) : HasTraces hσ φ.val (fieldTrace φ) :=
  φ.property.2.choose_spec

theorem trace_unique {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Tiling.Blk}
    {φ : FieldData σ X} {t t' : Traces X} (ht : HasTraces hσ φ t)
    (ht' : HasTraces hσ φ t') (x : X) (a : {a // a ∈ mi 2}) :
    EqOn (t x a) (t' x a) (cube x.val.pos) := by
  have h := (ht.1 x a).2.trans (ht'.1 x a).2.symm
  rw [← restrict_cubeInterior] at h
  have hsub : cubeInterior x.val ⊆ cube x.val.pos := by
    rw [← closure_cubeInterior]
    exact subset_closure
  have heq := Measure.eqOn_open_of_ae_eq h (cubeInterior_open x.val)
    ((ht.1 x a).1.mono hsub) ((ht'.1 x a).1.mono hsub)
  exact heq.of_subset_closure (ht.1 x a).1 (ht'.1 x a).1 hsub
    (by rw [closure_cubeInterior])

theorem trace_restrictSmooth {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Tiling.Blk}
    (φ : Sm) (x : X) (a : {a // a ∈ mi 2}) :
    EqOn ((fieldTrace (restrictSmooth σ hσ X φ)) x a) (pa a.val φ : E3 → ℝ) (cube x.val.pos) :=
  trace_unique (fieldHasTraces (restrictSmooth σ hσ X φ))
    ⟨fun x a => ⟨(sm_cont _).continuousOn, (smoothL2_ae x.val (pa a.val φ)).symm⟩,
      fun _ _ _ _ _ _ => rfl⟩ x a

/-- 限制到任意子块集。 -/
noncomputable def restrictField {σ : ℕ} {hσ : 2 ≤ σ} {X Y : Finset Tiling.Blk}
    (hYX : Y ⊆ X) : Field σ hσ X →ₗ[ℝ] Field σ hσ Y where
  toFun φ := ⟨WithLp.toLp 2 (fun x : Y => φ.val.ofLp ⟨x.val, hYX x.property⟩), by
    refine ⟨?_, ⟨fun x => fieldTrace φ ⟨x.val, hYX x.property⟩, ?_, ?_⟩⟩
    · intro x a
      exact φ.property.1 ⟨x.val, hYX x.property⟩ a
    · intro x a
      exact (fieldHasTraces φ).1 ⟨x.val, hYX x.property⟩ a
    · intro x y a z hx hy
      exact (fieldHasTraces φ).2 ⟨x.val, hYX x.property⟩ ⟨y.val, hYX y.property⟩ a z hx hy⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictField_restrictSmooth {σ : ℕ} {hσ : 2 ≤ σ} {X Y : Finset Tiling.Blk}
    (hYX : Y ⊆ X) (φ : Sm) :
    restrictField hYX (restrictSmooth σ hσ X φ) = restrictSmooth σ hσ Y φ := rfl

theorem trace_restrictField {σ : ℕ} {hσ : 2 ≤ σ} {X Y : Finset Tiling.Blk}
    (hYX : Y ⊆ X) (φ : Field σ hσ X) (x : Y) (a : {a // a ∈ mi 2}) :
    EqOn (fieldTrace (restrictField hYX φ) x a)
      (fieldTrace φ ⟨x.val, hYX x.property⟩ a) (cube x.val.pos) := by
  apply trace_unique (fieldHasTraces (restrictField hYX φ))
  refine ⟨fun y b => ?_, fun u v b z hu hv => ?_⟩
  · exact (fieldHasTraces φ).1 ⟨y.val, hYX y.property⟩ b
  · exact (fieldHasTraces φ).2 ⟨u.val, hYX u.property⟩ ⟨v.val, hYX v.property⟩ b z hu hv

end ConformalPhi4.BMS
