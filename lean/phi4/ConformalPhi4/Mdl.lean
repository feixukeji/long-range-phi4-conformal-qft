/-
具体的模型：胞腔的噪声与最粗的场的噪声；场、线性泛函 `X_v`、Cameron–Martin 公式。
-/
import ConformalPhi4.Coarse
import ConformalPhi4.ProdCM
import ConformalPhi4.AlgInst

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal Tiling ConformalPhi4.Lattice

namespace CD

variable (D : CD)

/-- `k_{l,x}` 作为 `L²` 的元。 -/
noncomputable def kv (l : List (Fin 3)) (x : E3) : HW := (D.kS_mem l x).toLp

lemma vA_ae {A : Set (ℝ × E3)} (hA : MeasurableSet A) (v : HW) : (vA A hA v : ℝ × E3 → ℝ) =ᵐ[volume] A.indicator v := MemLp.coeFn_toLp _

lemma vA_toLp {A : Set (ℝ × E3)} (hA : MeasurableSet A) {f : ℝ × E3 → ℝ} (hf : MemLp f 2 (volume : Measure (ℝ × E3))) : vA A hA hf.toLp = (hf.indicator hA).toLp := by
  refine Lp.ext ?_
  filter_upwards [vA_ae hA hf.toLp, hf.coeFn_toLp, (hf.indicator hA).coeFn_toLp] with p h1 h2 h3
  rw [h1, h3]
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp, indicator_of_mem hp, h2]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

lemma vA_add {A : Set (ℝ × E3)} (hA : MeasurableSet A) (a b : ℝ) (v w : HW) : vA A hA (a • v + b • w) = a • vA A hA v + b • vA A hA w := by
  refine Lp.ext ?_
  filter_upwards [vA_ae hA (a • v + b • w), vA_ae hA v, vA_ae hA w, Lp.coeFn_add (a • v) (b • w), Lp.coeFn_smul a v, Lp.coeFn_smul b w,
    Lp.coeFn_add (a • vA A hA v) (b • vA A hA w), Lp.coeFn_smul a (vA A hA v), Lp.coeFn_smul b (vA A hA w)] with p h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h7, Pi.add_apply, h8, h9, Pi.smul_apply, Pi.smul_apply, h2, h3]
  by_cases hp : p ∈ A
  · simp only [indicator_of_mem hp]; rw [h4, Pi.add_apply, h5, h6]; rfl
  · simp [indicator_of_notMem hp]

lemma inner_toLp {f g : ℝ × E3 → ℝ} (hf : MemLp f 2 (volume : Measure (ℝ × E3))) (hg : MemLp g 2 (volume : Measure (ℝ × E3))) : ⟪hf.toLp, hg.toLp⟫ = ∫ p, f p * g p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p h1 h2
  rw [h1, h2, real_inner_eq_re_inner ℝ]; simp [mul_comm]

lemma vA_inner {A : Set (ℝ × E3)} (hA : MeasurableSet A) (v w : HW) : ⟪vA A hA v, w⟫ = ∫ p in A, (v : ℝ × E3 → ℝ) p * (w : ℝ × E3 → ℝ) p := by
  have h := inner_toLp ((Lp.memLp v).indicator hA) (Lp.memLp w)
  rw [Lp.toLp_coeFn] at h
  rw [show vA A hA v = ((Lp.memLp v).indicator hA).toLp from rfl, h, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ A
  · simp only [indicator_of_mem hp]
  · simp only [indicator_of_notMem hp, zero_mul]

lemma vA_inner2 {A : Set (ℝ × E3)} (hA : MeasurableSet A) (v w : HW) : ⟪vA A hA v, vA A hA w⟫ = ⟪vA A hA v, w⟫ := by
  rw [vA_inner, vA_inner]
  refine setIntegral_congr_ae hA ?_
  filter_upwards [vA_ae hA w] with p h1 hp
  rw [h1, indicator_of_mem hp]

/-- 胞腔的核。 -/
theorem ker_kv {L : ℕ} (hL : 0 < L) (c : Blk) (l : List (Fin 3)) (x : E3) : ((D.GG L c).K.Dw l).k x = vA (cel L c) (cel_meas c) (D.kv l x) := by
  have e : ((D.GG L c).K.Dw l).k = (D.dm hL c).L l := by rw [D.GG_K hL]; exact Dm.ker_Dw (D.dm hL c) (Bc_cpt c) (fun p _ hx => D.Sc_supp hL c p hx) l
  rw [e, Dm.L, kv, vA_toLp]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun p => ?_)
  show (pw l (D.Sc L c p) : E3 → ℝ) x = _
  rw [pw_Sc]
  by_cases hp : p ∈ cel L c
  · rw [indicator_of_mem hp, indicator_of_mem hp, kS, if_pos (Tl_pos hL hp.1)]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

/-- 最粗的场的核。 -/
theorem GB_kv (K : Cof) (l : List (Fin 3)) {U : Set E3} (hU : IsOpen U) (h1 : ∀ x ∈ U, (K.χ : E3 → ℝ) x = 1) {x : E3} (hx : x ∈ U) :
    ((D.GB K).K.Dw l).k x = vA {p : ℝ × E3 | K.T < p.1} (gtT_meas K.T) (D.kv l x) := by
  rw [D.GB_k K l hU h1 hx, kv, vA_toLp]; rfl

/-- `F_g` 作为 `L²` 的元。 -/
noncomputable def Fw {g : E3 → ℝ} (hg : Measurable g) (hgi : Integrable g volume) : HW := (D.Fv_mem hg hgi).toLp

/-- Bochner 积分 `∫ g(x) k_x dx` 就是 `F_g`，限制到 `A` 上。 -/
theorem int_kv {A : Set (ℝ × E3)} (hA : MeasurableSet A) {g : E3 → ℝ} (hg : Measurable g) (hgi : Integrable g volume) {k : E3 → HW}
    (hk : Integrable (fun x => g x • k x) (volume : Measure E3)) (h : ∀ x, g x ≠ 0 → k x = vA A hA (D.kv [] x)) :
    ∫ x, g x • k x = vA A hA (D.Fw hg hgi) := by
  refine ext_inner_left ℝ fun w => ?_
  rw [← integral_inner hk]
  have e1 : ∀ x, ⟪w, g x • k x⟫ = g x * ∫ p, (A.indicator (w : ℝ × E3 → ℝ)) p * D.kS [] x p := fun x => by
    rw [inner_smul_right]
    by_cases hx : g x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [h x hx, real_inner_comm, vA_inner, ← integral_indicator hA]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(D.kS_mem [] x).coeFn_toLp] with p hp
      by_cases hpA : p ∈ A
      · rw [indicator_of_mem hpA, indicator_of_mem hpA, kv, hp, mul_comm]
      · rw [indicator_of_notMem hpA, indicator_of_notMem hpA, zero_mul]
  simp only [e1]
  have hwm : Measurable (w : ℝ × E3 → ℝ) := (Lp.stronglyMeasurable w).measurable
  rw [← (sm_inner (D.kS_joint []) (D.cK_nonneg _) (D.kS_sq []) hg hgi (hwm.indicator hA) ((Lp.memLp w).indicator hA)).2, real_inner_comm, vA_inner,
    ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [(D.Fv_mem hg hgi).coeFn_toLp] with p hp
  by_cases hpA : p ∈ A
  · rw [indicator_of_mem hpA, indicator_of_mem hpA, Fw, hp, mul_comm]; rfl
  · rw [indicator_of_notMem hpA, indicator_of_notMem hpA, zero_mul]

end CD

/-! ### 模型 -/

/-- 具体模型的数据。 -/
structure Md where
  s : SD
  K : CD.Cof
  /-- 场正确的区域的半径 -/
  Rg : ℝ
  hT : K.T = (s.L : ℝ) ^ (s.J + 1)
  hχ : ∀ x : E3, ‖x‖ < Rg → (K.χ : E3 → ℝ) x = 1
  cov : Rg + (s.L : ℝ) ^ (s.J + 1) + 2 ≤ s.Mc

namespace Md

open Classical in
section

variable (m : Md)

/-- 胞腔。 -/
abbrev C := {c // c ∈ m.s.Cl}

/-- 噪声的空间。 -/
abbrev Om := (m.C → Yc) × Xc

/-- 噪声的分布。 -/
noncomputable def P : Measure m.Om := (Measure.pi fun _ => γY).prod (stdγ ℕ)

instance : IsProbabilityMeasure m.P := by unfold P; infer_instance

lemma Lp : 0 < m.s.L := by have := m.s.large; omega

/-- 限制到胞腔。 -/
noncomputable def rc (c : m.C) (v : CD.HW) : CD.HW := CD.vA (CD.cel m.s.L c.1) (CD.cel_meas c.1) v

/-- 限制到 `τ > T`。 -/
noncomputable def rT (v : CD.HW) : CD.HW := CD.vA {p : ℝ × E3 | m.K.T < p.1} (CD.gtT_meas m.K.T) v

/-- 噪声的线性泛函。 -/
noncomputable def X (v : CD.HW) (u : m.Om) : ℝ := ∑ c, (lsv (m.rc c v)).lin (u.1 c).1 + (lsv (m.rT v)).lin u.2

/-- 方差。 -/
noncomputable def N (v : CD.HW) : ℝ := ∑ c, ‖m.rc c v‖ ^ 2 + ‖m.rT v‖ ^ 2

lemma N_nonneg (v : CD.HW) : 0 ≤ m.N v := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- 平移。 -/
noncomputable def shv (v : CD.HW) (u : m.Om) : m.Om := (sh (fun c => lsv (m.rc c v)) Finset.univ u.1, u.2 + (lsv (m.rT v)).c)

/-- 场。 -/
noncomputable def φ (u : m.Om) : Sm := (m.s.D.GB m.K).I u.2 + ∑ c, m.s.D.Ic m.s.L c.1 (u.1 c).1

lemma X_meas (v : CD.HW) : Measurable (m.X v) :=
  (Finset.measurable_sum _ fun c _ => (lsv (m.rc c v)).lin_meas.comp ((measurable_pi_apply c).comp measurable_fst).fst).add ((lsv (m.rT v)).lin_meas.comp measurable_snd)

lemma φ_meas : Measurable m.φ :=
  ((m.s.D.GB m.K).I_meas.comp measurable_snd).add (Finset.measurable_sum _ fun c _ => (m.s.D.Ic_meas c.1).comp ((measurable_pi_apply c).comp measurable_fst).fst)

lemma sh_meas {C : Type*} [Fintype C] [DecidableEq C] (v : C → LS) (A : Finset C) : Measurable (sh v A) := by
  refine measurable_pi_iff.2 fun d => ?_
  unfold sh; split_ifs
  · exact ((measurable_pi_apply d).fst.add_const _).prodMk (measurable_pi_apply d).snd
  · exact measurable_pi_apply d

lemma shv_meas (v : CD.HW) : Measurable (m.shv v) := ((sh_meas _ _).comp measurable_fst).prodMk (measurable_snd.add_const _)

/-- 几乎处处的性质由各坐标的性质得到。 -/
lemma ae_cell (c : m.C) {p : Xc → Prop} (h : ∀ᵐ ξ ∂(stdγ ℕ), p ξ) : ∀ᵐ u ∂m.P, p (u.1 c).1 := by
  have h1 : MeasurePreserving (fun u : m.Om => (u.1 c).1) m.P (stdγ ℕ) :=
    measurePreserving_fst.comp ((measurePreserving_eval (fun _ : m.C => γY) c).comp measurePreserving_fst)
  exact h1.quasiMeasurePreserving.ae h

lemma ae_B {p : Xc → Prop} (h : ∀ᵐ ξ ∂(stdγ ℕ), p ξ) : ∀ᵐ u ∂m.P, p u.2 :=
  (measurePreserving_snd (μ := (Measure.pi fun _ : m.C => γY)) (ν := stdγ ℕ)).quasiMeasurePreserving.ae h

/-- 线性。 -/
theorem X_comb (a b : ℝ) (v w : CD.HW) : ∀ᵐ u ∂m.P, m.X (a • v + b • w) u = a * m.X v u + b * m.X w u := by
  have h1 : ∀ᵐ u ∂m.P, ∀ c, (lsv (m.rc c (a • v + b • w))).lin (u.1 c).1 = a * (lsv (m.rc c v)).lin (u.1 c).1 + b * (lsv (m.rc c w)).lin (u.1 c).1 :=
    ae_all_iff.2 fun c => m.ae_cell c (LS.lin_comb _ fun n => by
      show ⟪fb n, m.rc c (a • v + b • w)⟫ = a * ⟪fb n, m.rc c v⟫ + b * ⟪fb n, m.rc c w⟫
      rw [rc, CD.vA_add, inner_add_right, inner_smul_right, inner_smul_right]; rfl)
  have h2 : ∀ᵐ u ∂m.P, (lsv (m.rT (a • v + b • w))).lin u.2 = a * (lsv (m.rT v)).lin u.2 + b * (lsv (m.rT w)).lin u.2 :=
    m.ae_B (LS.lin_comb _ fun n => by
      show ⟪fb n, m.rT (a • v + b • w)⟫ = a * ⟪fb n, m.rT v⟫ + b * ⟪fb n, m.rT w⟫
      rw [rT, CD.vA_add, inner_add_right, inner_smul_right, inner_smul_right]; rfl)
  filter_upwards [h1, h2] with u a1 a2
  unfold X
  rw [a2, Finset.sum_congr rfl fun c _ => a1 c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- **Cameron–Martin 公式。** -/
theorem cm (v : CD.HW) {F : m.Om → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F (m.shv v u) ∂m.P = ∫⁻ u, ENNReal.ofReal (Real.exp (m.X v u - m.N v / 2)) * F u ∂m.P := by
  have hw : Measurable fun u : m.Om => ENNReal.ofReal (Real.exp (m.X v u - m.N v / 2)) := ((m.X_meas v).sub_const _).exp.ennreal_ofReal
  unfold P
  have hF1 : Measurable fun u : m.Om => F (m.shv v u) := hF.comp (m.shv_meas v)
  have hF2 : Measurable fun u : m.Om => ENNReal.ofReal (Real.exp (m.X v u - m.N v / 2)) * F u := hw.mul hF
  rw [lintegral_prod_symm _ hF1.aemeasurable, lintegral_prod_symm _ hF2.aemeasurable]
  set sv : m.C → LS := fun c => lsv (m.rc c v) with hsv
  have e1 : ∀ β : Xc, ∫⁻ σ, F (m.shv v (σ, β)) ∂(Measure.pi fun _ => γY) =
      ∫⁻ σ, ENNReal.ofReal (Real.exp (lw sv Finset.univ σ)) * F (σ, β + (lsv (m.rT v)).c) ∂(Measure.pi fun _ => γY) := fun β => by
    have h := cm_lm sv Finset.univ (F := fun σ => F (σ, β + (lsv (m.rT v)).c)) (hF.comp (measurable_id.prodMk measurable_const)) 0
    rw [lmarginal_univ, lmarginal_univ] at h
    exact h
  simp only [e1]
  have hm : Measurable fun q : Xc × (m.C → Yc) => ENNReal.ofReal (Real.exp (lw sv Finset.univ q.2)) * F (q.2, q.1) :=
    ((lw_meas _ _).exp.ennreal_ofReal.comp measurable_snd).mul (hF.comp measurable_swap)
  have h2 := (lsv (m.rT v)).cm (fun β => ∫⁻ σ, ENNReal.ofReal (Real.exp (lw sv Finset.univ σ)) * F (σ, β) ∂(Measure.pi fun _ => γY)) hm.lintegral_prod_right'
  rw [h2]
  refine lintegral_congr fun β => ?_
  have hmβ : Measurable fun σ : m.C → Yc => ENNReal.ofReal (Real.exp (lw sv Finset.univ σ)) * F (σ, β) :=
    ((lw_meas _ _).exp.ennreal_ofReal).mul (hF.comp measurable_prodMk_right)
  rw [mul_comm, ← lintegral_const_mul _ hmβ]
  refine lintegral_congr fun σ => ?_
  show _ = ENNReal.ofReal (Real.exp (m.X v (σ, β) - m.N v / 2)) * F (σ, β)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  simp only [lw, X, N, hsv, lsv_norm, Finset.sum_sub_distrib]
  rw [← Finset.sum_div]; ring

/-- 指数矩。 -/
theorem X_exp (v : CD.HW) : ∫⁻ u, ENNReal.ofReal (Real.exp (m.X v u)) ∂m.P = ENNReal.ofReal (Real.exp (m.N v / 2)) := by
  have h := m.cm v (F := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h
  have e : ∀ u, ENNReal.ofReal (Real.exp (m.X v u)) = ENNReal.ofReal (Real.exp (m.N v / 2)) * ENNReal.ofReal (Real.exp (m.X v u - m.N v / 2)) := fun u => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp only [e]
  rw [lintegral_const_mul _ ((m.X_meas v).sub_const _).exp.ennreal_ofReal, ← h, mul_one]

/-! ### 场与线性泛函 -/

/-- 场在一点的导数。 -/
theorem φ_X (l : List (Fin 3)) {x : E3} (hx : ‖x‖ < m.Rg) : ∀ᵐ u ∂m.P, (pw l (m.φ u) : E3 → ℝ) x = m.X (m.s.D.kv l x) u := by
  have h1 : ∀ᵐ u ∂m.P, ∀ c : m.C, (pw l (m.s.D.Ic m.s.L c.1 (u.1 c).1) : E3 → ℝ) x = (lsv (m.rc c (m.s.D.kv l x))).lin (u.1 c).1 :=
    ae_all_iff.2 fun c => m.ae_cell c (by
      have h3 := (m.s.D.GG m.s.L c.1).pw_Li l x
      rw [m.s.D.ker_kv m.Lp c.1 l x] at h3; exact h3)
  have h2 : ∀ᵐ u ∂m.P, (pw l ((m.s.D.GB m.K).I u.2) : E3 → ℝ) x = (lsv (m.rT (m.s.D.kv l x))).lin u.2 := m.ae_B (by
      have h3 := (m.s.D.GB m.K).pw_Li l x
      have h4 := m.s.D.GB_kv m.K l (U := Metric.ball 0 m.Rg) Metric.isOpen_ball (fun y hy => m.hχ y (mem_ball_zero_iff.1 hy)) (mem_ball_zero_iff.2 hx)
      rw [h4] at h3
      exact h3)
  filter_upwards [h1, h2] with u a1 a2
  rw [φ, map_add, map_sum]
  show (pw l ((m.s.D.GB m.K).I u.2) : E3 → ℝ) x + ((∑ c, pw l (m.s.D.Ic m.s.L c.1 (u.1 c).1) : Sm) : E3 → ℝ) x = _
  rw [Submodule.coe_sum, Finset.sum_apply, a2, Finset.sum_congr rfl fun c _ => a1 c, add_comm]; rfl

/-- 场的积分。 -/
theorem φ_int {g : E3 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hgR : ∀ x, g x ≠ 0 → ‖x‖ < m.Rg) :
    ∀ᵐ u ∂m.P, ∫ x, g x * (m.φ u : E3 → ℝ) x = m.X (m.s.D.Fw hg.measurable (hg.integrable_of_hasCompactSupport hgc)) u := by
  have hi : ∀ G : GF CD.HW, Integrable (fun x => g x • G.K.k x) (volume : Measure E3) := fun G =>
    (hg.smul G.K.cont).integrable_of_hasCompactSupport hgc.smul_right
  have h1 : ∀ᵐ u ∂m.P, ∀ c : m.C, ∫ x, g x * (m.s.D.Ic m.s.L c.1 (u.1 c).1 : E3 → ℝ) x =
      (lsv (m.rc c (m.s.D.Fw hg.measurable (hg.integrable_of_hasCompactSupport hgc)))).lin (u.1 c).1 :=
    ae_all_iff.2 fun c => m.ae_cell c (by
      have := (m.s.D.GG m.s.L c.1).int_Li hg hgc
      rw [m.s.D.int_kv (CD.cel_meas c.1) hg.measurable (hg.integrable_of_hasCompactSupport hgc) (hi _) fun x _ => m.s.D.ker_kv m.Lp c.1 [] x] at this
      exact this)
  have h2 : ∀ᵐ u ∂m.P, ∫ x, g x * ((m.s.D.GB m.K).I u.2 : E3 → ℝ) x =
      (lsv (m.rT (m.s.D.Fw hg.measurable (hg.integrable_of_hasCompactSupport hgc)))).lin u.2 := m.ae_B (by
      have := (m.s.D.GB m.K).int_Li hg hgc
      rw [m.s.D.int_kv (CD.gtT_meas m.K.T) hg.measurable (hg.integrable_of_hasCompactSupport hgc) (hi _) fun x hx => m.s.D.GB_kv m.K [] (U := Metric.ball 0 m.Rg)
        Metric.isOpen_ball (fun y hy => m.hχ y (mem_ball_zero_iff.1 hy)) (mem_ball_zero_iff.2 (hgR x hx))] at this
      exact this)
  filter_upwards [h1, h2] with u a1 a2
  have hI : ∀ f : Sm, Integrable (fun x => g x * (f : E3 → ℝ) x) (volume : Measure E3) := fun f => (hg.mul (sm_cont f)).integrable_of_hasCompactSupport hgc.mul_right
  have e : ∀ x, g x * (m.φ u : E3 → ℝ) x = g x * ((m.s.D.GB m.K).I u.2 : E3 → ℝ) x + ∑ c, g x * (m.s.D.Ic m.s.L c.1 (u.1 c).1 : E3 → ℝ) x := fun x => by
    rw [← Finset.mul_sum, ← mul_add]; congr 1
    show ((m.s.D.GB m.K).I u.2 : E3 → ℝ) x + ((∑ c, m.s.D.Ic m.s.L c.1 (u.1 c).1 : Sm) : E3 → ℝ) x = _
    rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [e]
  rw [integral_add (hI _) (integrable_finsetSum _ fun c _ => hI _), integral_finsetSum _ fun c _ => hI _, a2, Finset.sum_congr rfl fun c _ => a1 c, add_comm]; rfl

/-- 平移后的场。 -/
theorem φ_sh (v : CD.HW) : ∀ᵐ u ∂m.P, m.φ (m.shv v u) = m.φ u + ((m.s.D.GB m.K).K.tst (m.rT v) + ∑ c, (m.s.D.GG m.s.L c.1).K.tst (m.rc c v)) := by
  have h1 : ∀ᵐ u ∂m.P, ∀ c : m.C, (u.1 c).1 ∈ (m.s.D.GG m.s.L c.1).Dom := ae_all_iff.2 fun c => m.ae_cell c (m.s.D.GG m.s.L c.1).ae_Dom
  have h2 : ∀ᵐ u ∂m.P, u.2 ∈ (m.s.D.GB m.K).Dom := m.ae_B (m.s.D.GB m.K).ae_Dom
  filter_upwards [h1, h2] with u a1 a2
  have e1 : (m.s.D.GB m.K).I (u.2 + (lsv (m.rT v)).c) = (m.s.D.GB m.K).I u.2 + (m.s.D.GB m.K).K.tst (m.rT v) :=
    ((m.s.D.GB m.K).I_add a2 ((m.s.D.GB m.K).co_mem (m.rT v))).trans (congrArg _ ((m.s.D.GB m.K).I_co (m.rT v)))
  have e2 : ∀ c : m.C, m.s.D.Ic m.s.L c.1 ((m.shv v u).1 c).1 = m.s.D.Ic m.s.L c.1 (u.1 c).1 + (m.s.D.GG m.s.L c.1).K.tst (m.rc c v) := fun c => by
    have : ((m.shv v u).1 c).1 = (u.1 c).1 + (lsv (m.rc c v)).c := by simp [shv, sh]
    rw [this]
    exact ((m.s.D.GG m.s.L c.1).I_add (a1 c) ((m.s.D.GG m.s.L c.1).co_mem (m.rc c v))).trans (congrArg _ ((m.s.D.GG m.s.L c.1).I_co (m.rc c v)))
  show (m.s.D.GB m.K).I (u.2 + (lsv (m.rT v)).c) + ∑ c, m.s.D.Ic m.s.L c.1 ((m.shv v u).1 c).1 = _
  rw [e1, Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_add_distrib, φ]; abel

end

end Md

end FC

end Flow

end ConformalPhi4
