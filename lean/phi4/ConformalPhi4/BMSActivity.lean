import ConformalPhi4.BMSField
import ConformalPhi4.BMSJet
import ConformalPhi4.BMSKernel

/-! B0 的活动度、调节子和聚合物范数，以及与光滑场喷射的比较。 -/

open Set MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

private theorem trace_add (φ ψ : Field σ hσ X) (x : X) (a : {a // a ∈ mi 2}) :
    EqOn ((fieldTrace (φ + ψ)) x a) (fun y => (fieldTrace φ) x a y + (fieldTrace ψ) x a y) (cube x.val.pos) := by
  apply trace_unique (fieldHasTraces (φ + ψ))
  refine ⟨?_, fun u v b z hu hv => ?_⟩
  · intro u b
    have hφ := (fieldHasTraces φ).1 u b
    have hψ := (fieldHasTraces ψ).1 u b
    exact ⟨hφ.1.add hψ.1, (hφ.2.add hψ.2).trans (Lp.coeFn_add _ _).symm⟩
  · exact congrArg₂ (· + ·) ((fieldHasTraces φ).2 u v b z hu hv)
      ((fieldHasTraces ψ).2 u v b z hu hv)

private theorem trace_smul (c : ℝ) (φ : Field σ hσ X) (x : X) (a : {a // a ∈ mi 2}) :
    EqOn ((fieldTrace (c • φ)) x a) (fun y => c * (fieldTrace φ) x a y) (cube x.val.pos) := by
  apply trace_unique (fieldHasTraces (c • φ))
  refine ⟨?_, fun u v b z hu hv => ?_⟩
  · intro u b
    have hφ := (fieldHasTraces φ).1 u b
    exact ⟨continuousOn_const.mul hφ.1, (hφ.2.const_smul c).trans (Lp.coeFn_smul _ _).symm⟩
  · exact congrArg (c * ·) ((fieldHasTraces φ).2 u v b z hu hv)

/-- 闭块上的连续迹，作为场的线性函数。 -/
noncomputable def traceL (x : X) (a : {a // a ∈ mi 2}) :
    Field σ hσ X →ₗ[ℝ] C(↥(cube x.val.pos), ℝ) where
  toFun φ := ⟨fun y => (fieldTrace φ) x a y, ((fieldHasTraces φ).1 x a ).1.domRestrict⟩
  map_add' φ ψ := ContinuousMap.ext fun y => trace_add φ ψ x a y.property
  map_smul' c φ := ContinuousMap.ext fun y => trace_smul c φ x a y.property

/-- B0 的方向范数，取所有块、阶数至多二的所有多重指标的最大值。 -/
noncomputable def directionNorm (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) :
    Seminorm ℝ (Field σ hσ X) :=
  (univ : Finset (X × {a // a ∈ mi 2})).sup fun xa =>
    (normSeminorm ℝ C(↥(cube xa.1.val.pos), ℝ)).comp (traceL xa.1 xa.2)

theorem directionNorm_restrict_le (φ : Sm) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ X, C2 x.pos φ ≤ M) :
    directionNorm σ hσ X (restrictSmooth σ hσ X φ) ≤ M := by
  apply Seminorm.finset_sup_apply_le hM
  rintro ⟨x, a⟩ _
  apply (ContinuousMap.norm_le _ hM).2
  intro y
  change |(fieldTrace (restrictSmooth σ hσ X φ)) x a y.val| ≤ M
  rw [trace_restrictSmooth φ x a y.property]
  exact (le_C2 φ (mem_mi.1 a.property) y.property).trans (h x x.property)

/-- B0 的活动度及全部方向导数按 C² 方向范数的连续性。 -/
structure Activity (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) where
  toFun : Field σ hσ X → ℂ
  smooth : ContDiff ℝ 9 toFun
  finiteSharp : ∀ j ≤ 9, ∀ φ, sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j toFun φ) ≠ ⊤
  continuousSharp : ∀ j ≤ 9, ∀ φ, Tendsto
    (fun ψ => sharp (directionNorm σ hσ X)
      (iteratedFDeriv ℝ j toFun ψ - iteratedFDeriv ℝ j toFun φ)) (𝓝 φ) (𝓝 0)

instance : CoeFun (Activity σ hσ X) (fun _ => Field σ hσ X → ℂ) := ⟨Activity.toFun⟩

/-- B0 的逐场九阶范数。 -/
noncomputable def fieldJet (h : ℝ) (K : Field σ hσ X → ℂ) (φ : Field σ hσ X) : ℝ≥0∞ :=
  activityJet (directionNorm σ hσ X) h K φ

/-- 非零阶 Sobolev 项。 -/
noncomputable def gradientEnergy (φ : Field σ hσ X) : ℝ :=
  ∑ x : X, ∑ a : {a // a ∈ mi σ}, if a.val = 0 then 0 else ‖(φ.val.ofLp x).ofLp a‖ ^ 2

/-- 零阶 Sobolev 项。 -/
noncomputable def massEnergy (φ : Field σ hσ X) : ℝ :=
  ∑ x : X, ‖(φ.val.ofLp x).ofLp (zeroIndex σ)‖ ^ 2

/-- B0 的大场调节子。 -/
noncomputable def largeReg (κ : ℝ) (φ : Field σ hσ X) : ℝ :=
  Real.exp (κ * gradientEnergy φ)

/-- B0 的涨落调节子。 -/
noncomputable def fluctReg (κ α : ℝ) (ζ : Field σ hσ X) : ℝ :=
  largeReg κ ζ * Real.exp (α * massEnergy ζ)

/-- B0 的联合调节子。 -/
noncomputable def jointReg (κ α : ℝ) (ζ φ : Field σ hσ X) : ℝ :=
  largeReg κ (ζ + φ) * largeReg κ φ * fluctReg κ α ζ

/-- B0 的带调节子活动度范数。 -/
noncomputable def fieldNorm (h κ : ℝ) (K : Field σ hσ X → ℂ) : ℝ≥0∞ :=
  ⨆ φ, fieldJet h K φ / ENNReal.ofReal (largeReg κ φ)

/-- B0 的零场范数。 -/
noncomputable def zeroFieldNorm (h : ℝ) (K : Field σ hσ X → ℂ) : ℝ≥0∞ := fieldJet h K 0

/-- B0 的双场范数。所有导数对外场取。 -/
noncomputable def jointNorm (h κ α : ℝ) (K : Field σ hσ X → Field σ hσ X → ℂ) : ℝ≥0∞ :=
  ⨆ ζ, ⨆ φ, fieldJet h (K ζ) φ / ENNReal.ofReal (jointReg κ α ζ φ)

/-- B0 的双场零外场范数。 -/
noncomputable def fluctNorm (h κ α : ℝ) (K : Field σ hσ X → Field σ hσ X → ℂ) : ℝ≥0∞ :=
  ⨆ ζ, zeroFieldNorm h (K ζ) / ENNReal.ofReal (fluctReg κ α ζ)

/-- B0 的 A_p 权重。 -/
noncomputable def polymerWeight (L : ℕ) (p : ℝ) (X : Finset Blk) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ (p * X.card) * (L : ℝ) ^ (5 * X.card))

/-- 每个固定块上对含该块的聚合物求和，再对块取上确界。 -/
noncomputable def polymerNorm (L lev : ℕ) (p : ℝ) (n : Finset Blk → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ⨆ x : {x : Blk // x.lev = lev},
    ∑' X : {X : Finset Blk // IsPoly L lev X ∧ x.val ∈ X},
      polymerWeight L p X.val * n X.val

/-- 非负聚合物权指数时，带权全局范数控制任一单聚合物范数。 -/
theorem le_polymerNorm {L lev : ℕ} {p : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p)
    {X : Finset Blk} (hX : IsPoly L lev X) (n : Finset Blk → ℝ≥0∞) :
    n X ≤ polymerNorm L lev p n := by
  classical
  obtain ⟨x, hx⟩ := hX.1.1
  let y : {x : Blk // x.lev = lev} := ⟨x, hX.2 x hx⟩
  have hw : 1 ≤ polymerWeight L p X := by
    apply ENNReal.one_le_ofReal.2
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_pow₀ (by exact_mod_cast hL))
  let T := {Y : Finset Blk // IsPoly L lev Y ∧ y.val ∈ Y}
  let Y₀ : T := ⟨X, hX, hx⟩
  calc
    n X ≤ polymerWeight L p X * n X := le_mul_of_one_le_left zero_le hw
    _ ≤ ∑' Y : T, polymerWeight L p Y.val * n Y.val := ENNReal.le_tsum Y₀
    _ ≤ polymerNorm L lev p n := by
      unfold polymerNorm
      exact le_iSup (fun l : {l : Blk // l.lev = lev} =>
        ∑' Y : {Y : Finset Blk // IsPoly L lev Y ∧ l.val ∈ Y}, polymerWeight L p Y.val * n Y.val) y

/-- 完整九阶范数控制光滑限制的六阶方向喷射。 -/
theorem smooth_restriction_jet {K : Activity σ hσ X} {h : ℝ} (hh : 0 < h)
    (φ f : Sm) (hf : ∀ x ∈ X, C2 x.pos f ≤ h) :
    ENNReal.ofReal (JetK.J (fun t : ℝ =>
      K (restrictSmooth σ hσ X (φ + t • f))) 0) ≤
      fieldJet h K (restrictSmooth σ hσ X φ) := by
  simpa only [JetK.J, JetK.nj, JetN.Jn, map_add, map_smul, fieldJet] using
    diagonalJet_le_activityJet (directionNorm σ hσ X) hh K.smooth
      (restrictSmooth σ hσ X φ) (restrictSmooth σ hσ X f)
      (directionNorm_restrict_le f hh.le hf) (n := 6) (by decide)

theorem largeReg_restrictSmooth (κ : ℝ) (φ : Sm) :
    largeReg κ (restrictSmooth σ hσ X φ) =
      ∏ x ∈ X, Real.exp (κ * ∑ a ∈ (mi σ).filter (fun a => a ≠ 0), qI x (pa a) φ) := by
  classical
  rw [largeReg, ← Real.exp_sum]
  congr 1
  unfold gradientEnergy
  rw [Finset.mul_sum]
  simp only [restrictSmooth, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    smoothL2_norm_sq]
  rw [Finset.sum_coe_sort X (fun x => κ * ∑ a : {a // a ∈ mi σ},
    if a.val = 0 then 0 else qI x LinearMap.id (pa a.val φ))]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [Finset.sum_coe_sort (mi σ) (fun a => if a = 0 then 0 else qI x LinearMap.id (pa a φ)),
    Finset.sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0 <;> simp [ha, qI]

theorem massEnergy_restrictSmooth (φ : Sm) :
    massEnergy (restrictSmooth σ hσ X φ) = ∑ x ∈ X, qI x LinearMap.id φ := by
  unfold massEnergy
  simp only [restrictSmooth, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    smoothL2_norm_sq, zeroIndex, pa_zero]
  exact Finset.sum_coe_sort X (fun x => qI x LinearMap.id φ)

theorem largeReg_level (P : CPar) {L j : ℕ} (hL : Odd L) (hσ : 2 ≤ P.σ)
    (hX : ∀ x ∈ X, x.lev = j) (φ : Sm) :
    largeReg P.κ (restrictSmooth P.σ hσ X (lv P L j φ)) =
      ∏ x ∈ X, (fld P L hL).G x φ := by
  rw [largeReg_restrictSmooth]
  refine prod_congr rfl fun x hx => ?_
  simp only [Fld.G, fld, hX x hx]
  rfl

theorem jointReg_level (P : CPar) {L j : ℕ} (hL : Odd L) (hσ : 2 ≤ P.σ)
    (hX : ∀ x ∈ X, x.lev = j) (ζ φ : Sm) :
    jointReg P.κ P.α₀ (restrictSmooth P.σ hσ X (lv P L j ζ))
      (restrictSmooth P.σ hσ X (lv P L j φ)) =
      ∏ x ∈ X, (fld P L hL).Gh x ζ φ := by
  rw [jointReg, fluctReg, ← map_add, ← map_add, largeReg_level P hL hσ hX,
    largeReg_level P hL hσ hX, largeReg_level P hL hσ hX, massEnergy_restrictSmooth,
    Finset.mul_sum, Real.exp_sum]
  simp only [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun x hx => ?_
  simp only [Fld.G, Fld.Gh, ← Real.exp_add, fld, hX x hx]
  have hm : qI x LinearMap.id (lv P L j ζ) = qI x (lv P L j) ζ := rfl
  rw [hm]
  abel

/-- 逐场喷射由带调节子的单聚合物范数控制。 -/
theorem fieldJet_le_fieldNorm_mul (h κ : ℝ) (K : Field σ hσ X → ℂ) (φ : Field σ hσ X) :
    fieldJet h K φ ≤ fieldNorm h κ K * ENNReal.ofReal (largeReg κ φ) := by
  have hg : ENNReal.ofReal (largeReg κ φ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  exact (ENNReal.div_le_iff hg ENNReal.ofReal_ne_top).1
    (le_iSup (fun ψ => fieldJet h K ψ / ENNReal.ofReal (largeReg κ ψ)) φ)

theorem restrictSmooth_level_loc (P : CPar) {L j : ℕ} (hσ : 2 ≤ P.σ)
    (hX : ∀ x ∈ X, x.lev = j) {φ ψ : Sm}
    (he : ∀ x ∈ X, pn P L x (φ - ψ) = 0) :
    restrictSmooth P.σ hσ X (lv P L j φ) = restrictSmooth P.σ hσ X (lv P L j ψ) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext x
  apply WithLp.ofLp_injective
  funext a
  change smoothL2 x.val (pa a.val (lv P L j φ)) = smoothL2 x.val (pa a.val (lv P L j ψ))
  apply Lp.ext
  filter_upwards [smoothL2_ae x.val (pa a.val (lv P L j φ)),
    smoothL2_ae x.val (pa a.val (lv P L j ψ)), ae_restrict_mem (cb_meas x.val)] with y hφ hψ hy
  rw [hφ, hψ, ← hX x.val x.property]
  exact lv_eq P L (he x.val x.property) a.val y (cb_sub_cube hy)

/-- 在规范坐标光滑场上的单聚合物界，供 Fld.Bd 使用。 -/
theorem smooth_restriction_bd (P : CPar) {L j : ℕ} (hL : Odd L)
    (hσ : 2 ≤ P.σ) (hX : ∀ x ∈ X, x.lev = j) {K : Activity P.σ hσ X}
    {a : Sm → ℝ} (ha : Measurable a)
    (hreal : ∀ φ, (a φ : ℂ) = K (restrictSmooth P.σ hσ X (lv P L j φ)))
    {B : ℝ} (hB : 0 ≤ B) (hb : fieldNorm P.h P.κ K ≤ ENNReal.ofReal B) :
    (fld P L hL).Bd X a B := by
  refine ⟨⟨?_, ha, ?_⟩, ?_⟩
  · intro φ ψ he
    apply Complex.ofReal_injective
    rw [hreal, hreal, restrictSmooth_level_loc P hσ hX he]
  · intro φ T
    simp only [hreal, map_add]
    let S : (ℝ × ℝ) →L[ℝ] Field P.σ hσ X :=
      ((restrictSmooth P.σ hσ X).comp ((lv P L j).comp T)).toContinuousLinearMap
    exact (K.smooth.comp (contDiff_const.add S.contDiff)).of_le (by decide)
  · intro φ f hf
    have hd : ∀ x ∈ X, C2 x.pos (lv P L j f) ≤ P.h := by
      intro x hx
      have h := hf x hx
      change pn P L x f ≤ 1 at h
      rw [pn_apply, hX x hx, inv_mul_le_iff₀ (hpos P), mul_one] at h
      exact h
    have hj := smooth_restriction_jet (K := K) (hpos P) (lv P L j φ) (lv P L j f) hd
    simp only [hreal, map_add, map_smul] at hj ⊢
    have hN := (fieldJet_le_fieldNorm_mul P.h P.κ K
      (restrictSmooth P.σ hσ X (lv P L j φ))).trans
      (mul_le_mul_of_nonneg_right hb zero_le)
    rw [largeReg_level P hL hσ hX, ← ENNReal.ofReal_mul hB] at hN
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hB ((fld P L hL).prod_G_nonneg X φ))).1 (hj.trans hN)

end ConformalPhi4.BMS
