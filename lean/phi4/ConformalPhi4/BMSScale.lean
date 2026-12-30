import ConformalPhi4.BMSField
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! B0 中从粗块场到细块场的拉回。 -/

open Set MeasureTheory MeasureTheory.Measure Filter Topology
open scoped Pointwise ENNReal InnerProductSpace

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

theorem closure_cb (x : Blk) : closure (cb x) = cube x.pos :=
  le_antisymm (closure_minimal cb_sub_cube (cube_compact x.pos).isClosed)
    (closure_cubeInterior x ▸ closure_mono (cubeInterior_subset_cb x))

theorem interior_cb (x : Blk) : interior (cb x) = cubeInterior x := by
  rw [cb_eq, interior_pi_set finite_univ, cubeInterior]
  congr 1
  funext k
  exact interior_Ico

theorem shrink_cb {L : ℕ} (hL : Odd L) (x : Blk) :
    (fun y : E3 => (L : ℝ)⁻¹ • y) '' cb x ⊆ cb (up (L := L) x) := by
  rintro _ ⟨z, hz, rfl⟩
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hx : x ∈ kids L {up (L := L) x} := (Bulk.kids_one hL rfl).2 rfl
  have hz' : z ∈ (L : ℝ) • cb (up (L := L) x) := by
    rw [FSp.smul_cb hL (j := x.lev) rfl]
    exact mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hx, hz⟩⟩
  obtain ⟨u, hu, rfl⟩ := hz'
  change (L : ℝ)⁻¹ • ((L : ℝ) • u) ∈ cb (up (L := L) x)
  rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

theorem shrink_cube {L : ℕ} (hL : Odd L) (x : Blk) :
    (fun y : E3 => (L : ℝ)⁻¹ • y) '' cube x.pos ⊆ cube (up (L := L) x).pos := by
  rw [← closure_cb x, ← closure_cb (up (L := L) x)]
  exact Subset.trans (image_closure_subset_closure_image (continuous_const_smul _))
    (closure_mono (shrink_cb hL x))

theorem shrink_interior {L : ℕ} (hL : Odd L) (x : Blk) :
    (fun y : E3 => (L : ℝ)⁻¹ • y) '' cubeInterior x ⊆ cubeInterior (up (L := L) x) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  rw [← interior_cb (up (L := L) x)]
  apply interior_maximal
  · exact (image_mono (cubeInterior_subset_cb x)).trans (shrink_cb hL x)
  · exact (Homeomorph.smulOfNeZero ((L : ℝ)⁻¹) (inv_ne_zero hpos.ne')).isOpenMap _
      (cubeInterior_open x)

private theorem map_shrink (t : ℝ) (ht : 0 < t) (x : Blk) :
    Measure.map (fun y : E3 => t • y) (volume.restrict (cb x)) =
      ENNReal.ofReal ((t ^ Module.finrank ℝ E3)⁻¹) •
        (volume : Measure E3).restrict ((fun y => t • y) '' cb x) := by
  let e := (Homeomorph.smulOfNeZero t ht.ne' : E3 ≃ₜ E3).toMeasurableEquiv
  have h₁ : e ⁻¹' e '' cb x = cb x := e.injective.preimage_image _
  have h₂ : Measure.map (e : E3 → E3) volume =
      ENNReal.ofReal ((t ^ Module.finrank ℝ E3)⁻¹) • (volume : Measure E3) := by
    change Measure.map (fun y : E3 => t • y) volume = _
    rw [map_addHaar_smul _ ht.ne', abs_of_nonneg (by positivity)]
  change Measure.map (e : E3 → E3) (volume.restrict (cb x)) =
    ENNReal.ofReal ((t ^ Module.finrank ℝ E3)⁻¹) • volume.restrict (e '' cb x)
  ext A hA
  have hA' := e.measurable hA
  rw [Measure.map_apply e.measurable hA, Measure.restrict_apply hA', Measure.smul_apply,
    Measure.restrict_apply hA, ← Measure.smul_apply, ← h₂, Measure.map_apply e.measurable
      (hA.inter (e.measurableSet_image.mpr (cb_meas x))), preimage_inter, h₁]

theorem shrink_qmp {L : ℕ} (hL : Odd L) (x : Blk) :
    QuasiMeasurePreserving (fun y : E3 => (L : ℝ)⁻¹ • y)
      (volume.restrict (cb x)) (volume.restrict (cb (up (L := L) x))) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  refine ⟨measurable_const_smul _, ?_⟩
  rw [map_shrink _ (inv_pos.2 hpos)]
  exact (Measure.smul_absolutelyContinuous).trans
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (shrink_cb hL x) le_rfl))

private theorem memLp_shrink {L : ℕ} (hL : Odd L) (x : Blk)
    (u : BlockL2 (up (L := L) x)) :
    MemLp (fun y => u ((L : ℝ)⁻¹ • y)) 2 (volume.restrict (cb x)) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  apply MemLp.comp_of_map _ (measurable_const_smul _).aemeasurable
  rw [map_shrink _ (inv_pos.2 hpos)]
  exact ((Lp.memLp u).mono_measure (Measure.restrict_mono (shrink_cb hL x) le_rfl)).smul_measure
    ENNReal.ofReal_ne_top

/-- 细块上一个弱导数分量的拉回。 -/
noncomputable def shrinkL2 {L : ℕ} (hL : Odd L) (x : Blk) :
    BlockL2 (up (L := L) x) →ₗ[ℝ] BlockL2 x := by
  let hm := memLp_shrink hL x
  have hq := shrink_qmp hL x
  refine
    { toFun := fun u => (hm u).toLp _
      map_add' := ?_
      map_smul' := ?_ }
  · intro u v
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hm (u + v)), MemLp.coeFn_toLp (hm u),
      MemLp.coeFn_toLp (hm v), Lp.coeFn_add ((hm u).toLp _) ((hm v).toLp _),
      hq.ae_eq (Lp.coeFn_add u v)] with y huv hu hv hadd hsrc
    rw [huv, hadd, Pi.add_apply, hu, hv]
    exact hsrc
  · intro c u
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hm (c • u)), MemLp.coeFn_toLp (hm u),
      Lp.coeFn_smul c ((hm u).toLp _), hq.ae_eq (Lp.coeFn_smul c u)] with y hcu hu hsmul hsrc
    simp only [RingHom.id_apply]
    rw [hcu, hsmul, Pi.smul_apply, hu]
    exact hsrc

theorem shrinkL2_ae {L : ℕ} (hL : Odd L) (x : Blk) (u : BlockL2 (up (L := L) x)) :
    (shrinkL2 hL x u : E3 → ℝ) =ᵐ[volume.restrict (cb x)] fun y => u ((L : ℝ)⁻¹ • y) := by
  exact MemLp.coeFn_toLp (memLp_shrink hL x u)

private theorem shrink_test_support {L : ℕ} (hL : Odd L) (x : Blk) (ψ : Sm)
    (hψ : tsupport (ψ : E3 → ℝ) ⊆ cubeInterior x) :
    tsupport (scl 1 L ψ : E3 → ℝ) ⊆ cubeInterior (up (L := L) x) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hcomp : (scl 1 L ψ : E3 → ℝ) = fun y => (ψ : E3 → ℝ) ((L : ℝ) • y) := by
    funext y
    rw [scl_apply, one_mul]
  rw [hcomp]
  intro y hy
  have h1 := tsupport_comp_subset_preimage (ψ : E3 → ℝ) (continuous_const_smul (L : ℝ)) hy
  apply shrink_interior hL x
  exact ⟨(L : ℝ) • y, hψ h1, by simp only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]⟩

private theorem testDeriv_scl (a : MultiIndex) (c l : ℝ) (ψ : Sm) :
    testDeriv a (scl c l ψ) = scl (c * l ^ order a) l (testDeriv a ψ) := by
  simp only [testDeriv, Module.End.mul_apply, pdpow_scl, order, pow_add]
  congr 2
  ring

private theorem inner_smoothL2 (x : Blk) (u : BlockL2 x) (ψ : Sm) :
    ⟪u, smoothL2 x ψ⟫_ℝ = ∫ y in cb x, u y * (ψ : E3 → ℝ) y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothL2_ae x ψ] with y hy
  simp [hy, mul_comm]

private theorem inner_shrinkL2 {L : ℕ} (hL : Odd L) (x : Blk)
    (u : BlockL2 (up (L := L) x)) (ψ : Sm)
    (hψ : tsupport (ψ : E3 → ℝ) ⊆ cubeInterior x) :
    ⟪shrinkL2 hL x u, smoothL2 x ψ⟫_ℝ =
      (L : ℝ) ^ 3 * ⟪u, smoothL2 (up (L := L) x) (scl 1 L ψ)⟫_ℝ := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  let f : E3 → ℝ := fun y => u y * (scl 1 L ψ : E3 → ℝ) y
  have hzero {y : E3} (hy : y ∉ (L : ℝ)⁻¹ • cb x) : f y = 0 := by
    have hz : (L : ℝ) • y ∉ tsupport (ψ : E3 → ℝ) := fun ht => hy
      ⟨(L : ℝ) • y, cubeInterior_subset_cb x (hψ ht),
        by simp only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]⟩
    simp only [f, scl_apply, one_mul, image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hsub : ((L : ℝ)⁻¹ • cb x) ⊆ cb (up (L := L) x) := shrink_cb hL x
  have heq : (∫ y in (L : ℝ)⁻¹ • cb x, f y) = ∫ y in cb (up (L := L) x), f y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hzero hy).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hzero
        (fun hm => hy (hsub hm))).symm
  rw [inner_smoothL2, inner_smoothL2]
  calc
    _ = ∫ y in cb x, f ((L : ℝ)⁻¹ • y) := by
      apply integral_congr_ae
      filter_upwards [shrinkL2_ae hL x u] with y hy
      simp [hy, f, scl_apply, smul_smul, mul_inv_cancel₀ hpos.ne']
    _ = (L : ℝ) ^ 3 * ∫ y in cb (up (L := L) x), f y := by
      rw [Measure.setIntegral_comp_smul_of_pos _ _ _ (inv_pos.2 hpos), heq]
      simp [Module.finrank_fintype_fun_eq_card]

private theorem testDeriv_tsupport_subset (a : MultiIndex) (ψ : Sm) :
    tsupport (testDeriv a ψ : E3 → ℝ) ⊆ tsupport (ψ : E3 → ℝ) := by
  have hp (ν : Fin 3) (n : ℕ) (f : Sm) :
      tsupport (((pd ν : Module.End ℝ Sm) ^ n) f : E3 → ℝ) ⊆ tsupport (f : E3 → ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine (closure_minimal (fun y hy => ?_) isClosed_closure).trans ih
      by_contra he
      exact hy (by rw [pd_apply, fderiv_of_notMem_tsupport ℝ he, zero_apply])
  simp only [testDeriv, Module.End.mul_apply]
  exact (hp _ _ _).trans ((hp _ _ _).trans (hp _ _ _))

theorem weakJet_shrink {L : ℕ} (hL : Odd L) (x : Blk) (Δ : ℝ) (a : MultiIndex)
    {u d : BlockL2 (up (L := L) x)} (h : IsWeakJet (up (L := L) x) a u d) :
    IsWeakJet x a ((L : ℝ) ^ (-Δ) • shrinkL2 hL x u)
      ((L : ℝ) ^ (-Δ - order a) • shrinkL2 hL x d) := by
  intro ψ hψ
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have htest := (testDeriv_tsupport_subset a ψ).trans hψ
  rw [real_inner_smul_left, real_inner_smul_left, inner_shrinkL2 hL x d ψ hψ,
    inner_shrinkL2 hL x u _ htest, h _ (shrink_test_support hL x ψ hψ), testDeriv_scl]
  have hsc : scl (1 * (L : ℝ) ^ order a) L (testDeriv a ψ) =
      (L : ℝ) ^ order a • scl 1 L (testDeriv a ψ) := by
    ext y
    simp [scl_apply]
  rw [hsc, map_smul, real_inner_smul_right]
  have hp : (L : ℝ) ^ (-Δ - order a) * (L : ℝ) ^ order a = (L : ℝ) ^ (-Δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    congr 1
    ring
  linear_combination ((L : ℝ) ^ 3 * (-1 : ℝ) ^ order a *
    ⟪u, smoothL2 (up (L := L) x) (scl 1 L (testDeriv a ψ))⟫_ℝ) * hp

/-- B0 的细坐标场 φ_{L⁻¹}，可限制到任意指定的细块集。 -/
noncomputable def shrinkField {σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
    {L : ℕ} (hL : Odd L) (Δ : ℝ) (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) :
    Field σ hσ Z →ₗ[ℝ] Field σ hσ X where
  toFun φ := ⟨WithLp.toLp 2 fun x : X => WithLp.toLp 2 fun a : {a // a ∈ mi σ} =>
    (L : ℝ) ^ (-Δ - order a.val) •
      shrinkL2 hL x.val ((φ.val.ofLp ⟨up (L := L) x.val, hXZ x.val x.property⟩).ofLp a), by
    let u : X → Z := fun x => ⟨up (L := L) x.val, hXZ x.val x.property⟩
    refine ⟨?_, ⟨fun x a y => (L : ℝ) ^ (-Δ - order a.val) *
      fieldTrace φ (u x) a ((L : ℝ)⁻¹ • y), ?_, ?_⟩⟩
    · intro x a
      change IsWeakJet x.val a.val
        ((L : ℝ) ^ (-Δ - order (zeroIndex σ).val) •
          shrinkL2 hL x.val ((φ.val.ofLp (u x)).ofLp (zeroIndex σ)))
        ((L : ℝ) ^ (-Δ - order a.val) • shrinkL2 hL x.val ((φ.val.ofLp (u x)).ofLp a))
      simpa only [zeroIndex, order, Pi.zero_apply, add_zero, Nat.cast_zero, sub_zero] using
        (weakJet_shrink hL x.val Δ a.val (φ.property.1 (u x) a))
    · intro x a
      have hφ := (fieldHasTraces φ).1 (u x) a
      refine ⟨continuousOn_const.mul (hφ.1.comp (continuous_const_smul _).continuousOn
        (fun y hy => shrink_cube hL x.val ⟨y, hy, rfl⟩)), ?_⟩
      have h1 := (shrink_qmp hL x.val).ae_eq hφ.2
      let c := (L : ℝ) ^ (-Δ - order a.val)
      let d := (φ.val.ofLp (u x)).ofLp ⟨a.val, mem_mi.2 ((mem_mi.1 a.property).trans hσ)⟩
      exact ((h1.trans (shrinkL2_ae hL x.val d).symm).const_smul c).trans
        (Lp.coeFn_smul c (shrinkL2 hL x.val d)).symm
    · intro x y a z hx hy
      exact congrArg ((L : ℝ) ^ (-Δ - order a.val) * ·)
        ((fieldHasTraces φ).2 (u x) (u y) a _ (shrink_cube hL x.val ⟨z, hx, rfl⟩)
          (shrink_cube hL y.val ⟨z, hy, rfl⟩))⟩
  map_add' φ ψ := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext x
    apply WithLp.ofLp_injective
    funext a
    simp only [WithLp.ofLp_add, Pi.add_apply, Submodule.coe_add, map_add, smul_add]
  map_smul' c φ := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext x
    apply WithLp.ofLp_injective
    funext a
    simp only [WithLp.ofLp_smul, Pi.smul_apply, Submodule.coe_smul, map_smul]
    exact smul_comm _ _ _

theorem shrinkField_restrictSmooth {σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
    {L : ℕ} (hL : Odd L) (Δ : ℝ) (hXZ : ∀ x ∈ X, up (L := L) x ∈ Z) (φ : Sm) :
    shrinkField hL Δ hXZ (restrictSmooth σ hσ Z φ) =
      restrictSmooth σ hσ X (scl ((L : ℝ) ^ (-Δ)) ((L : ℝ)⁻¹) φ) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext x
  apply WithLp.ofLp_injective
  funext a
  change (L : ℝ) ^ (-Δ - order a.val) •
      shrinkL2 hL x.val (smoothL2 (up (L := L) x.val) (pa a.val φ)) =
    smoothL2 x.val (pa a.val (scl ((L : ℝ) ^ (-Δ)) ((L : ℝ)⁻¹) φ))
  rw [pa_scl]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((L : ℝ) ^ (-Δ - order a.val))
      (shrinkL2 hL x.val (smoothL2 (up (L := L) x.val) (pa a.val φ))),
    shrinkL2_ae hL x.val (smoothL2 (up (L := L) x.val) (pa a.val φ)),
    (shrink_qmp hL x.val).ae_eq (smoothL2_ae (up (L := L) x.val) (pa a.val φ)),
    smoothL2_ae x.val (scl ((L : ℝ) ^ (-Δ) * (L : ℝ)⁻¹ ^ order a.val) ((L : ℝ)⁻¹) (pa a.val φ))]
    with y h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₃
  rw [h₁, Pi.smul_apply, h₂, h₃]
  change (L : ℝ) ^ (-Δ - order a.val) • (pa a.val φ : E3 → ℝ) ((L : ℝ)⁻¹ • y) =
    (smoothL2 x.val (scl ((L : ℝ) ^ (-Δ) * (L : ℝ)⁻¹ ^ order a.val) ((L : ℝ)⁻¹)
      (pa a.val φ)) : E3 → ℝ) y
  rw [h₄, scl_apply, smul_eq_mul, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hpos.le,
    ← Real.rpow_add hpos, sub_eq_add_neg]

end ConformalPhi4.BMS
