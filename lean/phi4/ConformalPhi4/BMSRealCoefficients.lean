import ConformalPhi4.BMSConcreteStep

/-! A11 的复抽取系数与实坐标的极化定义一致。 -/

open Finset MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling

private theorem iteratedDeriv_ofReal_re (f : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    (((iteratedDeriv m (fun t => (f t : ℂ)) s).re : ℝ) : ℂ) =
      iteratedDeriv m (fun t => (f t : ℂ)) s := by
  let F : ℝ → ℂ := fun t => (f t : ℂ)
  have he : Complex.conjCLE ∘ F = F := by
    funext t
    simp [F, Function.comp_apply]
  have h := Complex.conjCLE.iteratedFDeriv_comp_left (f := F) (x := s) (i := m)
  rw [he] at h
  have ha := congrArg (fun D : ℝ [×m]→L[ℝ] ℂ => D (fun _ => 1)) h
  change (iteratedFDeriv ℝ m F s) (fun _ => 1) =
    Complex.conjCLE ((iteratedFDeriv ℝ m F s) (fun _ => 1)) at ha
  rw [iteratedDeriv_eq_iteratedFDeriv]
  apply Complex.conj_eq_iff_re.1
  exact ha.symm

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} {σ : ℕ} {hσ : 2 ≤ σ}

/-- A11 的涨落喷射在实限制上转成 OneStep.rj。 -/
theorem extractionJet_ofReal (P : Measure Ω) (ζ : Ω → Sm) (U : Ust Sm)
    {X : Finset Blk} (R : Field σ hσ X → ℂ)
    (hR : ∀ φ : Sm, R (restrictSmooth σ hσ X φ) = (U.R X φ : ℂ))
    (f : Sm) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ =>
      averagedR P (fun sample => restrictSmooth σ hσ X (ζ sample)) R
        (t • restrictSmooth σ hσ X f)) 0 = (FSp.rj P ζ U X f m : ℂ) := by
  have he : (fun t : ℝ =>
      averagedR P (fun sample => restrictSmooth σ hσ X (ζ sample)) R
        (t • restrictSmooth σ hσ X f)) =
      fun t : ℝ => (FSp.Rsh P ζ U X (t • f) : ℂ) := by
    funext t
    rw [averagedR, FSp.Rsh, ← integral_complex_ofReal]
    congr 1
    funext sample
    rw [← map_smul, ← map_add, hR]
  rw [he, FSp.rj]
  have hline : Fld.ln (FSp.Rsh P ζ U X) 0 f = fun t =>
      (FSp.Rsh P ζ U X (t • f) : ℂ) := by
    funext t
    rw [Fld.ln, zero_add]
  rw [hline]
  exact (iteratedDeriv_ofReal_re (fun t => FSp.Rsh P ζ U X (t • f)) m 0).symm

/-- 六项 A11 抽取系数与 OneStep 的四个实系数定义一致。 -/
theorem extractR_ofReal (P : CPar) (hL : Odd L) (M : Measure Ω) (ζ : Ω → Sm)
    (U : Ust Sm) (D : Cov) {X : Finset Blk} (R : Field σ hσ X → ℂ)
    (hR : ∀ φ : Sm, R (restrictSmooth σ hσ X φ) = (U.R X φ : ℂ)) :
    extractR M (fun sample => restrictSmooth σ hσ X (ζ sample)) R (U.g : ℂ) (U.μ : ℂ)
      ((fsp P L hL).ct D) =
      fun i => ((![FSp.al4 (crd P L hL) M ζ U D X,
        FSp.al2 (crd P L hL) M ζ U D X,
        FSp.al1 (crd P L hL) M ζ U D X 0,
        FSp.al1 (crd P L hL) M ζ U D X 1,
        FSp.al1 (crd P L hL) M ζ U D X 2,
        FSp.al0 (crd P L hL) M ζ U D X] : Fin 6 → ℝ) i : ℂ) := by
  unfold extractR
  simp only [← map_add]
  let T := crd P L hL
  let j := fun (m : ℕ) (f : Sm) => iteratedDeriv m (fun t : ℝ =>
    averagedR M (fun sample => restrictSmooth σ hσ X (ζ sample)) R
      (t • restrictSmooth σ hσ X f)) 0
  have hj (f : Sm) (m : ℕ) : j m f = (FSp.rj M ζ U X f m : ℂ) :=
    extractionJet_ofReal M ζ U R hR f m
  change remainderCoefficients X.card (U.g : ℂ) (U.μ : ℂ) ((fsp P L hL).ct D)
    (j 0 T.one) (j 2 T.one) (j 4 T.one)
      (fun ν => (j 2 (T.one + T.xc X ν) - j 2 T.one - j 2 (T.xc X ν)) / 2) = _
  simp only [hj]
  funext i
  fin_cases i <;>
    simp [remainderCoefficients, FSp.al4, FSp.al2, FSp.al1, FSp.al0, FSp.V0,
      FSp.V2, FSp.V4, T, div_eq_mul_inv] <;>
    ring_nf
  all_goals simp

/-- A11 的真空抽取项在实限制上就是 OneStep.F0。 -/
theorem extractF₀_ofReal (P : CPar) (hL : Odd L) (M : Measure Ω) (ζ : Ω → Sm)
    (U : Ust Sm) (D : Cov) (R : ∀ X : Finset Blk, Field σ hσ X → ℂ)
    (hR : ∀ X (φ : Sm), R X (restrictSmooth σ hσ X φ) = (U.R X φ : ℂ))
    (W : Finset Blk) (l : Blk) :
    extractF₀ L P.dφ D ((fsp P L hL).gL U : ℂ) W l
      (fun X => extractR M (fun sample => restrictSmooth σ hσ X (ζ sample))
        (R X) (U.g : ℂ) (U.μ : ℂ) ((fsp P L hL).ct D)) =
      (FSp.F0 (crd P L hL) M ζ U D W l : ℂ) := by
  classical
  unfold extractF₀ FSp.F0
  have hsec : covarianceSection L P.dφ D 4 W = (fsp P L hL).csec D 4 W := rfl
  rw [hsec]
  push_cast
  congr 1
  refine sum_congr rfl fun X _ => sum_congr rfl fun _ _ => ?_
  rw [extractR_ofReal P hL M ζ U D (R X) (hR X)]
  simp only [wickConstant, Matrix.cons_val]
  rfl

/-- A11 的复耦合更新在实输入上就是 OneStep 的两个实耦合。 -/
theorem nextCouplings_ofReal {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (P : CPar) (hσ : 2 ≤ P.σ) (hL : Odd L) (M : Measure Ω) (ζ : Ω → Sm)
    (U : Ust Sm) (D : Cov) (R : ∀ X : Finset Blk, Field P.σ hσ X → ℂ)
    (hR : ∀ X (φ : Sm), R X (restrictSmooth P.σ hσ X φ) = (U.R X φ : ℂ)) :
    nextCouplings L P.dφ D (U.g : ℂ) (U.μ : ℂ)
      (fun X => extractR M (fun sample => restrictSmooth P.σ hσ X (ζ sample))
        (R X) (U.g : ℂ) (U.μ : ℂ) ((fsp P L hL).ct D)) =
      ((FSp.gn (crd P L hL) M ζ U D : ℂ), (FSp.μn (crd P L hL) M ζ U D : ℂ)) := by
  simp only [nextCouplings, fun X => extractR_ofReal P hL M ζ U D (R X) (hR X),
    FSp.gn, FSp.μn, FSp.gL, FSp.A4, FSp.A2, Matrix.cons_val, Matrix.cons_val_zero]
  push_cast
  rfl

/-- 在覆盖区域内，逐块拼合的规范场等于光滑场的规范求值。 -/
theorem fieldValue_restrictSmooth_eq (P : CPar) {L j : ℕ} (hL : Odd L)
    (hσ : 2 ≤ P.σ) {X : Finset Blk} (hlev : ∀ x ∈ X, x.lev = j)
    {x : Blk} (hx : x ∈ X) {y : E3} (hy : y ∈ cb x) (φ : Sm) :
    fieldValue (restrictSmooth P.σ hσ X (lv P L j φ)) y = (fsp P L hL).evj j y φ := by
  classical
  rw [fieldValue, Finset.sum_eq_single (⟨x, hx⟩ : X)]
  · rw [Set.indicator_of_mem hy, trace_restrictSmooth _ _ _ (cb_sub_cube hy)]
    change (pa 0 (lv P L j φ) : E3 → ℝ) y = _
    rw [pa_zero]
    rfl
  · intro b _ hbx
    apply Set.indicator_of_notMem
    intro hb
    exact Set.disjoint_left.1 (FSp.cb_disj hlev b.property hx
      (fun h => hbx (Subtype.ext h))) hb hy
  · simp

/-- B0 的二阶活动度乘 Wick 权，在实核的任意等价类代表上对应 OneStep。 -/
theorem localQV_ofReal (P : CPar) {L j : ℕ} (hL : Odd L) (hσ : 2 ≤ P.σ)
    (X : Finset Blk) (c : CW) (w : WeightedKernels)
    (h₁ : w.rep 0 =ᵐ[volume] fun z => (c.w1 (WithLp.ofLp z) : ℂ))
    (h₂ : w.rep 1 =ᵐ[volume] fun z => (c.w2 (WithLp.ofLp z) : ℂ))
    (h₃ : w.rep 2 =ᵐ[volume] fun z => (c.w3 (WithLp.ofLp z) : ℂ))
    (g m : ℝ) (φ : Sm) :
    let ψ := restrictSmooth P.σ hσ X (lv P L j φ)
    localQ L j (g : ℂ) c.C w ψ * Complex.exp (-potential Set.univ (g : ℂ) (m : ℂ) (c.C 0) ψ) =
      ((fsp P L hL).QV j X c g m φ : ℂ) := by
  classical
  dsimp only
  by_cases hX : IsPoly L j X
  swap
  · simp [localQ, FSp.QV, hX]
  rw [FSp.QV, if_pos hX, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    ← potential_restrictSmooth P hL hσ hX.2]
  congr 1
  rw [localQ, if_pos hX, FSp.Qf, Complex.ofReal_mul, Complex.ofReal_pow, ← integral_complex_ofReal]
  congr 1
  have hd : QuasiMeasurePreserving (fun z : E3 × E3 => z.1 - z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  apply integral_congr_ae
  have hm : ∀ᵐ z ∂(volume : Measure (E3 × E3)).restrict (tX X), z ∈ tX X :=
    ae_restrict_mem (tX_meas X)
  filter_upwards [hm, ae_restrict_of_ae (he.ae_eq h₁), ae_restrict_of_ae (he.ae_eq h₂),
      ae_restrict_of_ae (he.ae_eq h₃)] with z hz hz₁ hz₂ hz₃
  obtain ⟨a, ha, b, hb, hza, hzb, _⟩ := hz
  simp only [Function.comp_apply, WithLp.ofLp_toLp] at hz₁ hz₂ hz₃
  dsimp only
  rw [fieldValue_restrictSmooth_eq P hL hσ hX.2 ha hza,
    fieldValue_restrictSmooth_eq P hL hσ hX.2 hb hzb, hz₁, hz₂, hz₃]
  push_cast
  rfl

private theorem blockValue_smooth {s : Sm} {l : Blk} {y : E3} (hy : y ∈ cube l.pos) :
    blockValue (restrictSmooth σ hσ {l} s) y = (s : E3 → ℝ) y := by
  rw [blockValue, trace_restrictSmooth _ _ _ hy]
  change (pa 0 s : E3 → ℝ) y = _
  rw [pa_zero]

private theorem blockPartial_smooth {s : Sm} {l : Blk} {y : E3} (ν : Fin 3) (hy : y ∈ cube l.pos) :
    blockPartial (restrictSmooth σ hσ {l} s) ν y = (pd ν s : E3 → ℝ) y := by
  rw [blockPartial, trace_restrictSmooth _ _ _ hy, pa_single]

/-- The coarse Q extraction is the coarse block term in OneStep.Fx. -/
theorem extractQ_ofReal (P : CPar) (hσ : 2 ≤ P.σ) (hL : Odd L) (U : Ust Sm) (D : Cov)
    (W : Finset Blk) {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    extractQ L P.dφ D ((fsp P L hL).gL U : ℂ) W (restrictSmooth P.σ hσ {l} (lv P L 1 φ)) =
      ((fsp P L hL).loc l ((fsp P L hL).aQ U D W) φ : ℂ) := by
  rw [extractQ, ← integral_const_mul, FSp.loc, ← integral_complex_ofReal]
  apply setIntegral_congr_fun (cb_meas l)
  intro y hy
  dsimp only
  rw [blockValue_smooth (cb_sub_cube hy)]
  have hv : (lv P L 1 φ : E3 → ℝ) y = (fsp P L hL).evj l.lev y φ := by rw [hl]; rfl
  rw [hv]
  simp only [FSp.aQ, Matrix.cons_val_zero, Matrix.cons_val, zero_mul, add_zero]
  have hsec (p : ℕ) : covarianceSection L P.dφ D p W y = (fsp P L hL).csec D p W y := rfl
  simp only [hsec]
  push_cast
  ring

theorem unscale_lv (P : CPar) (hL : Odd L) (φ : Sm) :
    scl ((L : ℝ) ^ (-P.dφ)) ((L : ℝ)⁻¹) (lv P L 1 φ) = φ := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL.pos
  ext y
  rw [scl_apply, lv_apply]
  simp only [Nat.cast_one, one_mul, pow_one, smul_smul, mul_inv_cancel₀ hLp.ne', one_smul,
    ← mul_assoc, ← Real.rpow_add hLp, neg_add_cancel, Real.rpow_zero]

private theorem loc_constant_sum (P : CPar) (hL : Odd L) {α : Type*} (s : Finset α)
    (a : α → Fin 6 → ℝ) (x : Blk) (φ : Sm) :
    (fsp P L hL).loc x (fun _ i => ∑ j ∈ s, a j i) φ =
      ∑ j ∈ s, (fsp P L hL).loc x (fun _ => a j) φ := by
  have hval : Continuous (fun y => (fsp P L hL).evj x.lev y φ) :=
    continuous_const.mul ((sm_cont φ).comp (continuous_const_smul _))
  have hder (ν : Fin 3) : Continuous (fun y => (fsp P L hL).dvj x.lev ν y φ) :=
    continuous_const.mul ((sm_cont (pd ν φ)).comp (continuous_const_smul _))
  simp only [FSp.loc]
  rw [← integral_finset_sum]
  · congr 1
    funext y
    simp only [Finset.sum_mul, Finset.sum_add_distrib]
  · intro j hj
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact x.pos)
    have h0 := hder 0
    have h1 := hder 1
    have h2 := hder 2
    fun_prop

open Classical in
/-- The fine R extraction agrees with the sum of fine block terms in OneStep.Fx. -/
theorem localExtractR_ofReal (P : CPar) (hσ : 2 ≤ P.σ) (hL : Odd L)
    (W : Finset Blk) (a : Finset Blk → Fin 6 → ℝ) {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    localExtractR L P.dφ W (fun X i => (a X i : ℂ)) (restrictSmooth P.σ hσ {l} (lv P L 1 φ)) =
      (↑(∑ x ∈ kids L {l}, (fsp P L hL).loc x
        (fun _ i => ∑ X ∈ (FSp.clos L W).filter (fun X => x ∈ X), a X i) φ) : ℂ) := by
  classical
  have hterm (x : Blk) (hxl : up (L := L) x = l) (X : Finset Blk) :
      (∫ y in cb x, extractionPolynomial (fun i => (a X i : ℂ))
        ((L : ℝ) ^ (-P.dφ) * blockValue (restrictSmooth P.σ hσ {l} (lv P L 1 φ)) ((L : ℝ)⁻¹ • y))
        (fun ν => (L : ℝ) ^ (-P.dφ - 1) *
          blockPartial (restrictSmooth P.σ hσ {l} (lv P L 1 φ)) ν ((L : ℝ)⁻¹ • y))) =
        ((fsp P L hL).loc x (fun _ => a X) φ : ℂ) := by
    rw [FSp.loc, ← integral_complex_ofReal]
    apply setIntegral_congr_fun (cb_meas x)
    intro y hy
    have hy' : (L : ℝ)⁻¹ • y ∈ cube l.pos :=
      cb_sub_cube (hxl ▸ shrink_cb hL x ⟨y, hy, rfl⟩)
    have hx : x.lev = 0 := by
      have hh := congrArg Blk.lev hxl
      simp only [up, hl] at hh
      omega
    have hv : (L : ℝ) ^ (-P.dφ) * (lv P L 1 φ : E3 → ℝ) ((L : ℝ)⁻¹ • y) =
        (fsp P L hL).evj x.lev y φ := by
      rw [← scl_apply, unscale_lv P hL, hx]
      simp [FSp.evj, fsp, evl]
    have hd (ν : Fin 3) : (L : ℝ) ^ (-P.dφ - 1) *
        (pd ν (lv P L 1 φ) : E3 → ℝ) ((L : ℝ)⁻¹ • y) =
        (fsp P L hL).dvj x.lev ν y φ := by
      have hLp : (0 : ℝ) < L := by exact_mod_cast hL.pos
      rw [sub_eq_add_neg, Real.rpow_add hLp, Real.rpow_neg_one, ← scl_apply, ← pd_scl,
        unscale_lv P hL, hx]
      simp [FSp.dvj, fsp, evl]
    dsimp only
    simp only [blockValue_smooth hy', blockPartial_smooth _ hy', hv, hd,
      extractionPolynomial, Fin.sum_univ_three]
    push_cast
    simp only [mul_assoc]
  rw [localExtractR]
  simp only [loc_constant_sum, Complex.ofReal_sum]
  calc
    _ = ∑ X ∈ FSp.clos L W, ∑ x ∈ (kids L {l}).filter (fun x => x ∈ X),
        ((fsp P L hL).loc x (fun _ => a X) φ : ℂ) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      have heq : X.filter (fun x => up (L := L) x = l) =
          (kids L {l}).filter (fun x => x ∈ X) := by
        ext x
        simp [Bulk.kids_one hL hl, and_comm]
      exact Finset.sum_congr heq fun x hx => hterm x ((Bulk.kids_one hL hl).1 (mem_filter.1 hx).1) X
    _ = _ := by simp only [sum_filter]; rw [Finset.sum_comm]

/-- A11 的场依赖抽取项等于 OneStep.Fx 减去真空项。 -/
theorem extractF₁_ofReal (P : CPar) (hL : Odd L) (M : Measure Ω) (ζ : Ω → Sm)
    (U : Ust Sm) (D : Cov) (R : ∀ X : Finset Blk, Field σ hσ X → ℂ)
    (hσP : P.σ = σ)
    (hR : ∀ X (φ : Sm), R X (restrictSmooth σ hσ X φ) = (U.R X φ : ℂ))
    (W : Finset Blk) {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    extractF₁ L P.dφ D ((fsp P L hL).gL U : ℂ) W
      (fun X => extractR M (fun sample => restrictSmooth σ hσ X (ζ sample))
        (R X) (U.g : ℂ) (U.μ : ℂ) ((fsp P L hL).ct D))
      (restrictSmooth σ hσ {l} (lv P L 1 φ)) =
      ((FSp.Fx (crd P L hL) M ζ U D W l φ - FSp.F0 (crd P L hL) M ζ U D W l : ℝ) : ℂ) := by
  subst σ
  unfold extractF₁
  rw [extractF₀_ofReal P hL M ζ U D R hR, extractQ_ofReal P hσ hL U D W hl]
  let T := crd P L hL
  let a (X : Finset Blk) : Fin 6 → ℝ := ![FSp.al4 T M ζ U D X, FSp.al2 T M ζ U D X,
    FSp.al1 T M ζ U D X 0, FSp.al1 T M ζ U D X 1, FSp.al1 T M ζ U D X 2, FSp.al0 T M ζ U D X]
  have heq : (fun X => extractR M (fun sample => restrictSmooth P.σ hσ X (ζ sample))
      (R X) (U.g : ℂ) (U.μ : ℂ) ((fsp P L hL).ct D)) = fun X i => (a X i : ℂ) :=
    funext fun X => extractR_ofReal P hL M ζ U D (R X) (hR X)
  rw [heq, localExtractR_ofReal P hσ hL W a hl]
  simp only [FSp.Fx, if_pos hl, FSp.Fl, Complex.ofReal_sub, Complex.ofReal_add]
  rfl

end ConformalPhi4.BMS
