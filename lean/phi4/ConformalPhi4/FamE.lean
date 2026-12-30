/-
光滑截断的线性泛函的三角函数满足引理 15.7 的前提。
-/
import ConformalPhi4.FamD
import ConformalPhi4.ShapeSm

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-! ### 方块的连通性 -/

open Classical in
section

/-- 单位块的方块。 -/
noncomputable def Bxk (R : ℕ) : Finset Blk := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) R).image (Blk.mk 0)

lemma mem_Bxk {R : ℕ} {x : Blk} : x ∈ Bxk R ↔ x.lev = 0 ∧ ∀ k, |x.pos k| ≤ R := by
  unfold Bxk
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact ⟨rfl, fun k => abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ha k))⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.2 ⟨x.pos, Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 (h2 k)), by rw [← h1]⟩

lemma tch0 (L : ℕ) {x y : Blk} (hx : x.lev = 0) (hy : y.lev = 0) (h : ∀ k, |x.pos k - y.pos k| ≤ 1) : Tch L x y := fun i => by
  have h1 : ctr L x i = x.pos i := by simp [ctr, hx]
  have h2 : ctr L y i = y.pos i := by simp [ctr, hy]
  have h3 : side L x = 1 := by simp [side, hx]
  have h4 : side L y = 1 := by simp [side, hy]
  have := h i
  rw [h1, h2, h3, h4]; linarith

lemma Bxk_conn (L R : ℕ) : Conn (Tch L) (Bxk R) := by
  refine ⟨⟨⟨0, 0⟩, mem_Bxk.2 ⟨rfl, fun k => by simp⟩⟩, fun 𝒜 h𝒜 ⟨a, ha⟩ hcl => Finset.Subset.antisymm h𝒜 fun b hb => ?_⟩
  have key : ∀ n : ℕ, ∀ a ∈ 𝒜, (∀ k, |b.pos k - a.pos k| ≤ n) → b ∈ 𝒜 := by
    intro n
    induction n with
    | zero =>
      intro a ha h
      have h1 : a = b := by
        refine Blk.ext ((mem_Bxk.1 (h𝒜 ha)).1.trans (mem_Bxk.1 hb).1.symm) (funext fun k => ?_)
        have := h k; rw [Nat.cast_zero, abs_nonpos_iff] at this; omega
      exact h1 ▸ ha
    | succ n ih =>
      intro a ha h
      obtain ⟨a1, a2⟩ := mem_Bxk.1 (h𝒜 ha)
      obtain ⟨b1, b2⟩ := mem_Bxk.1 hb
      set c : Blk := ⟨0, fun k => if a.pos k < b.pos k then a.pos k + 1 else if b.pos k < a.pos k then a.pos k - 1 else a.pos k⟩ with hc
      have hcp : ∀ k, c.pos k = if a.pos k < b.pos k then a.pos k + 1 else if b.pos k < a.pos k then a.pos k - 1 else a.pos k := fun k => rfl
      have hcB : c ∈ Bxk R := mem_Bxk.2 ⟨rfl, fun k => by
        have h1 := abs_le.1 (a2 k); have h2 := abs_le.1 (b2 k)
        rw [hcp k, abs_le]; split_ifs <;> constructor <;> omega⟩
      have hca : c ∈ 𝒜 := by
        by_contra hn
        refine hcl a ha c hcB hn (tch0 L a1 rfl fun k => ?_)
        rw [hcp k, abs_le]; split_ifs <;> constructor <;> omega
      refine ih c hca fun k => ?_
      have h1 := abs_le.1 (h k)
      push_cast at h1
      rw [hcp k, abs_le]; split_ifs <;> constructor <;> omega
  obtain ⟨a1, a2⟩ := mem_Bxk.1 (h𝒜 ha)
  obtain ⟨b1, b2⟩ := mem_Bxk.1 hb
  refine key (2 * R) a ha fun k => ?_
  have h1 := abs_le.1 (a2 k); have h2 := abs_le.1 (b2 k)
  push_cast; rw [abs_le]; constructor <;> omega

end

/-- 方块覆盖球。 -/
lemma Bxk_cov {R : ℕ} {y : E3} (hy : ‖y‖ ≤ R) : ∃ x ∈ Bxk R, y ∈ cb x := by
  refine ⟨⟨0, fun k => ⌊y k + 1 / 2⌋⟩, mem_Bxk.2 ⟨rfl, fun k => ?_⟩, fun k => ?_⟩
  · have h1 := abs_le.1 ((norm_le_pi_norm y k).trans hy)
    show |⌊y k + 1 / 2⌋| ≤ (R : ℤ)
    rw [abs_le]
    constructor
    · rw [Int.le_floor]; push_cast; linarith [h1.1]
    · rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith [h1.2]
  · have h1 := Int.floor_le (y k + 1 / 2); have h2 := Int.lt_floor_add_one (y k + 1 / 2)
    constructor <;> · show _; simp only; linarith

/-! ### 线性泛函 -/

/-- 检验函数：可积，支集在 `‖x‖ ≤ R`。 -/
structure Tst (f : E3 → ℝ) (R : ℕ) : Prop where
  int : Integrable f volume
  supp : ∀ y, (R : ℝ) < ‖y‖ → f y = 0

/-- `φ(f)`。 -/
noncomputable def ell (f : E3 → ℝ) (φ : Sm) : ℝ := ∫ y, (φ : E3 → ℝ) y * f y

variable {f : E3 → ℝ} {R : ℕ}

lemma Tst.mul_int (T : Tst f R) (φ : Sm) : Integrable (fun y => (φ : E3 → ℝ) y * f y) volume := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn (sm_cont φ).continuousOn
  have h1 : Integrable (fun y => f y * (Metric.closedBall (0 : E3) R).indicator (φ : E3 → ℝ) y) volume := by
    refine T.int.mul_bdd (c := max C 0) (((sm_cont φ).measurable.indicator Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : E3) R
    · rw [indicator_of_mem hy]; exact (hC y hy).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  refine h1.congr (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : E3) R
  · simp only [indicator_of_mem hy]; ring
  · have : f y = 0 := T.supp y (by rwa [mem_closedBall_zero_iff, not_le] at hy)
    simp only [this]; ring

lemma Tst.line (T : Tst f R) (φ g : Sm) (t : ℝ) : ell f (φ + t • g) = ell f φ + t * ell f g := by
  unfold ell
  rw [← integral_const_mul, ← integral_add (T.mul_int φ) ((T.mul_int g).const_mul t)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show ((φ : E3 → ℝ) y + t * (g : E3 → ℝ) y) * f y = _
  ring

lemma Tst.meas (T : Tst f R) : Measurable (ell f) := by
  obtain ⟨f', hf', he⟩ := T.int.aestronglyMeasurable
  have h1 : ell f = fun φ : Sm => ∫ y, (φ : E3 → ℝ) y * f' y := funext fun φ => integral_congr_ae (he.mono fun y hy => by simp only [hy])
  rw [h1]
  have h2 : Measurable fun q : Sm × E3 => (q.1 : E3 → ℝ) q.2 * f' q.2 := joint_meas.mul (hf'.measurable.comp measurable_snd)
  exact (h2.stronglyMeasurable.integral_prod_right').measurable

variable {s : SD} {v : VB s}

/-- 块上的场值由半范数控制。 -/
lemma pt_le (P : CPar) {x : Blk} (hx : x.lev = 0) {y : E3} (hy : y ∈ cb x) (g : Sm) : |(g : E3 → ℝ) y| ≤ P.h * (fld P s.L s.odd).p x g := by
  have h := (fsp P s.L s.odd).ev_le x y hy g
  rw [hx] at h
  simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul, pow_zero, one_smul] at h
  exact h

lemma Tst.loc (T : Tst f R) (P : CPar) {φ ψ : Sm} (h : ∀ x ∈ Bxk R, (fld P s.L s.odd).p x (φ - ψ) = 0) : ell f φ = ell f ψ := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · obtain ⟨x, hx, hyx⟩ := Bxk_cov hy
    have h1 := pt_le (s := s) P (mem_Bxk.1 hx).1 hyx (φ - ψ)
    rw [h x hx, mul_zero] at h1
    have h2 : (φ : E3 → ℝ) y - (ψ : E3 → ℝ) y = 0 := abs_nonpos_iff.1 h1
    simp only [sub_eq_zero.1 h2]
  · simp only [T.supp y (not_le.1 hy), mul_zero]

lemma Tst.le (T : Tst f R) (P : CPar) {g : Sm} (h : ∀ x ∈ Bxk R, (fld P s.L s.odd).p x g ≤ 1) : |ell f g| ≤ P.h * ∫ y, |f y| := by
  have hh := hpos P
  unfold ell
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (T.mul_int g).abs (T.int.abs.const_mul _) fun y => ?_)
  simp only [abs_mul]
  by_cases hy : ‖y‖ ≤ R
  · obtain ⟨x, hx, hyx⟩ := Bxk_cov hy
    have h1 := pt_le (s := s) P (mem_Bxk.1 hx).1 hyx g
    exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_of_le_one_right hh.le (h x hx))) (abs_nonneg _)
  · simp only [T.supp y (not_le.1 hy), abs_zero, mul_zero, le_refl]

/-! ### 界 -/

/-- 插入 `(1 + cos (φ(f) + c))/2`。 -/
noncomputable def Oc (f : E3 → ℝ) (c : ℝ) (φ : Sm) : ℝ := (1 + Real.cos (ell f φ + c)) / 2

lemma Oc0 (c : ℝ) (φ : Sm) : 0 ≤ Oc f c φ := by unfold Oc; linarith [Real.neg_one_le_cos (ell f φ + c)]

lemma Oc1 (c : ℝ) (φ : Sm) : Oc f c φ ≤ 1 := by unfold Oc; linarith [Real.cos_le_one (ell f φ + c)]

lemma Tst.Oc_meas (T : Tst f R) (c : ℝ) : Measurable (Oc f c) := by
  unfold Oc; exact ((Real.measurable_cos.comp (T.meas.add_const c)).const_add 1).div_const 2

lemma ccos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos]
  have h1 : ∀ w : ℂ, ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := fun w => by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have h2 := h1 (z * Complex.I); have h3 := h1 (-z * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one] at h2 h3
  rw [norm_neg] at h3
  rw [norm_div, Complex.norm_ofNat]
  have := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  linarith

lemma ccos_le' (a b : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖Complex.cos (a + b * z)‖ ≤ Real.exp (2 * |b|) := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h0 : |b * z.im| ≤ 2 * |b| := by
    rw [abs_mul]; have := (Complex.abs_im_le_norm z).trans hz; nlinarith [abs_nonneg b]
  have h1 := abs_le.1 h0
  have e1 : ((((a : ℂ) + b * z) * Complex.I)).re = -(b * z.im) := by simp
  have e2 : ((-((a : ℂ) + b * z) * Complex.I)).re = b * z.im := by simp
  have h2 : ‖Complex.exp (((a : ℂ) + b * z) * Complex.I)‖ ≤ Real.exp (2 * |b|) := by rw [Complex.norm_exp, e1]; exact Real.exp_le_exp.2 (by linarith [h1.1])
  have h3 : ‖Complex.exp (-((a : ℂ) + b * z) * Complex.I)‖ ≤ Real.exp (2 * |b|) := by rw [Complex.norm_exp, e2]; exact Real.exp_le_exp.2 h1.2
  have := norm_add_le (Complex.exp (((a : ℂ) + b * z) * Complex.I)) (Complex.exp (-((a : ℂ) + b * z) * Complex.I))
  linarith

/-- 界的常数。 -/
noncomputable def cO (v : VB s) (f : E3 → ℝ) (R : ℕ) : ℝ := 2 * (Real.exp (2 * (v.P.h * ∫ y, |f y|)) * Real.exp ((Bxk R).card * |FSp.Cst v.A₀ v.g₀ v.P.h|))

lemma cO_pos : 0 < cO v f R := by unfold cO; positivity

/-- **插入的界。** -/
theorem Tst.bd (T : Tst f R) (c : ℝ) : (fld v.P s.L s.odd).Bd (Bxk R) (fun φ => Oc f c φ * ∏ x ∈ Bxk R, Real.exp (-v.B.V x φ)) (cO v f R) := by
  set F := fld v.P s.L s.odd with hF
  set E : FSp F := fsp v.P s.L s.odd with hE
  set S := Bxk R with hS
  have hA := A0_nonneg v
  -- 解析延拓
  set H : Sm → Sm → ℂ → ℂ := fun φ g z => (1 + Complex.cos (((ell f φ + c : ℝ) : ℂ) + (ell f g : ℝ) * z)) / 2 * Complex.exp (-∑ x ∈ S, E.locC x (FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)) φ g z) with hH
  have hHd : ∀ φ g, Differentiable ℂ (H φ g) := fun φ g => by
    have h1 : Differentiable ℂ fun z : ℂ => ∑ x ∈ S, E.locC x (FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)) φ g z :=
      Differentiable.fun_sum fun x _ => FSp.locC_entire hA ((v.good x.lev).coef v.g0 x) φ g
    have h2 : Differentiable ℂ fun z : ℂ => ((ell f φ + c : ℝ) : ℂ) + (ell f g : ℝ) * z := (differentiable_id.const_mul _).const_add _
    exact ((h2.ccos.const_add 1).div_const 2).mul h1.neg.cexp
  have hHr : ∀ φ g (t : ℝ), (((Oc f c (φ + t • g) * ∏ x ∈ S, Real.exp (-v.B.V x (φ + t • g)) : ℝ)) : ℂ) = H φ g t := fun φ g t => by
    rw [hH, Oc, T.line, ← Real.exp_sum, Finset.sum_neg_distrib]
    have h1 : ∀ x ∈ S, ((v.B.V x (φ + t • g) : ℝ) : ℂ) = E.locC x (FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)) φ g t := fun x _ => by rw [FSp.locC_real, v.Veq]
    simp only
    rw [← Finset.sum_congr rfl h1]
    push_cast
    congr 4; ring
  have hN : ∀ x, F.NiceN 2 {x} (v.B.V x) := fun x => by
    have e : v.B.V x = E.loc x (FSp.cV (v.gk x.lev) (v.μk x.lev) (v.ck x.lev)) := funext fun φ => v.Veq x φ
    rw [e]; exact FSp.loc_nice hA ((v.good x.lev).coef v.g0 x) 2
  refine ⟨⟨fun φ ψ h => ?_, ?_, fun φ T' => ?_⟩, fun φ g hg => ?_⟩
  · have h1 : ell f φ = ell f ψ := T.loc (s := s) v.P h
    simp only [Oc, h1]
    congr 1
    exact Finset.prod_congr rfl fun x hx => by rw [(hN x).loc φ ψ fun y hy => by rw [Finset.mem_singleton.1 hy]; exact h x hx]
  · exact (T.Oc_meas c).mul (Finset.measurable_prod _ fun x _ => (hN x).meas.neg.exp)
  · have h1 : ∀ x ∈ S, F.Nice S fun φ => Real.exp (-v.B.V x φ) := fun x hx =>
      ((v.B.nice_V x).neg.exp).mono (Finset.singleton_subset_iff.2 hx)
    have h2 := (Fld.Nice.prod S h1).sm φ T'
    simp only [Complex.ofReal_mul]
    refine ContDiff.mul ?_ h2
    have h3 : (fun q : ℝ × ℝ => ((Oc f c (φ + T' q) : ℝ) : ℂ)) = fun q =>
        (((1 + Real.cos (ell f φ + (q.1 * ell f (T' (1, 0)) + q.2 * ell f (T' (0, 1))) + c)) / 2 : ℝ) : ℂ) := by
      funext q
      have h6 : φ + T' q = (φ + q.2 • T' (0, 1)) + q.1 • T' (1, 0) := by
        rw [← map_smul, ← map_smul, add_assoc, ← map_add]; congr 2; ext <;> simp
      rw [Oc, h6, T.line, T.line]; congr 3; ring_nf
    rw [h3]
    refine Complex.ofRealCLM.contDiff.comp ?_
    exact (contDiff_const.add ((contDiff_const.add ((contDiff_fst.mul contDiff_const).add
      (contDiff_snd.mul contDiff_const))).add contDiff_const).cos).div_const 2
  · simp only [hHr]
    have hb : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖H φ g z‖ ≤ Real.exp (2 * (v.P.h * ∫ y, |f y|)) * Real.exp (S.card * |FSp.Cst v.A₀ v.g₀ v.P.h|) := fun z hz => by
      rw [hH]; simp only
      rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le
      · rw [norm_div, Complex.norm_ofNat]
        have h1 := ccos_le' (ell f φ + c) (ell f g) hz
        have h2 : Real.exp (2 * |ell f g|) ≤ Real.exp (2 * (v.P.h * ∫ y, |f y|)) := Real.exp_le_exp.2 (by linarith [T.le (s := s) v.P hg])
        have h3 := norm_add_le (1 : ℂ) (Complex.cos (((ell f φ + c : ℝ) : ℂ) + (ell f g : ℝ) * z))
        have h4 : (1 : ℝ) ≤ Real.exp (2 * |ell f g|) := Real.one_le_exp (by positivity)
        rw [norm_one] at h3
        linarith
      · rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum]
        refine Real.exp_le_exp.2 ?_
        rw [← Finset.sum_neg_distrib, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
        have h3 := FSp.stab (E := E) v.g0 (v.good x.lev).lo (v.good x.lev).hi (v.good x.lev).c2 (v.good x.lev).c0 (φ := φ) (hg x hx) hz
        have h4 := le_abs_self (FSp.Cst v.A₀ v.g₀ v.P.h)
        have h5 : 0 ≤ v.g₀ / 2 * E.h ^ 4 * E.q x φ := by have := v.g0; have := E.h_pos; have := FSp.q_nonneg (E := E) x φ; positivity
        have e : E.h = v.P.h := rfl
        rw [e] at h3 h5
        linarith
    refine (JetN.Jn_entire (hHd φ g) (by positivity) hb _).trans ?_
    have h1 : 1 ≤ ∏ x ∈ S, F.G x φ := by simpa using F.prod_G_mono (Finset.empty_subset S) φ
    exact le_mul_of_one_le_right cO_pos.le h1

end FC

end Flow

end ConformalPhi4
