/-
引理 15.12：未揭示的部分 `∫ g ζ` 的条件指数矩。
-/
import ConformalPhi4.ShF3

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Reveal

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- 部分积分中几乎处处的替换。 -/
lemma lm_congr_ae {A : Finset C} {σ : C → Yc} {f f' : (C → Yc) → ℝ≥0∞} {p : C → Xc → Prop} (hp : ∀ c ∈ A, ∀ᵐ ξ ∂(stdγ ℕ), p c ξ)
    (h : ∀ τ : C → Yc, (∀ c ∈ A, p c (τ c).1) → f τ = f' τ) : (∫⋯∫⁻_A, f ∂fun _ => γY) σ = (∫⋯∫⁻_A, f' ∂fun _ => γY) σ := by
  unfold lmarginal
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ y ∂(Measure.pi fun _ : A => γY), ∀ c : A, p c.1 (y c).1 := ae_all_iff.2 fun c => by
    have h2 : MeasurePreserving (fun y : ∀ _ : A, Yc => (y c).1) (Measure.pi fun _ : A => γY) (stdγ ℕ) :=
      measurePreserving_fst.comp (measurePreserving_eval (fun _ : A => γY) c)
    exact h2.quasiMeasurePreserving.ae (hp c.1 c.2)
  filter_upwards [h1] with y hy
  refine h _ fun c hc => ?_
  rw [Function.updateFinset, dif_pos hc]; exact hy ⟨c, hc⟩

end Reveal

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma CD.cell_int (D : CD) {L : ℕ} (hL : 0 < L) (c : Blk) {g : Sm} (hg : Cs g) :
    ∀ᵐ ξ ∂(stdγ ℕ), ∫ x, (g : E3 → ℝ) x * (D.Ic L c ξ : E3 → ℝ) x = (lsv (vA (cel L c) (cel_meas c) (D.Fs hg))).lin ξ := by
  have h1 := (D.GG L c).int_Li (sm_cont g) hg
  have hi : Integrable (fun x => (g : E3 → ℝ) x • (D.GG L c).K.k x) (volume : Measure E3) := ((sm_cont g).smul (D.GG L c).K.cont).integrable_of_hasCompactSupport hg.smul_right
  rw [D.int_kv (CD.cel_meas c) (sm_m g) (sm_i hg) hi fun x _ => D.ker_kv hL c [] x] at h1
  exact h1

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm} {g : Sm} (hg : Cs g)

/-- 胞腔的向量。 -/
noncomputable def wv (b : Sm) {g : Sm} (hg : Cs g) (c : (s.alg b).C) : LS := lsv (vA (cel s.L c.1) (cel_meas c.1) (s.D.Fs hg))

variable (b g) in
/-- 胞腔集 `A` 的噪声对 `g` 的积分。 -/
noncomputable def YA (A : Finset (s.alg b).C) (τ : (s.alg b).C → Yc) : ℝ := ∫ x, (g : E3 → ℝ) x * ((∑ c ∈ A, s.D.Ic s.L c.1 (τ c).1 : Sm) : E3 → ℝ) x

lemma gYi (hg : Cs g) (f : Sm) : Integrable (fun x => (g : E3 → ℝ) x * (f : E3 → ℝ) x) (volume : Measure E3) :=
  ((sm_cont g).mul (sm_cont f)).integrable_of_hasCompactSupport hg.mul_right

lemma YA_sum (hg : Cs g) (A : Finset (s.alg b).C) (τ : (s.alg b).C → Yc) : YA b g A τ = ∑ c ∈ A, ∫ x, (g : E3 → ℝ) x * (s.D.Ic s.L c.1 (τ c).1 : E3 → ℝ) x := by
  rw [YA, ← integral_finsetSum _ fun c _ => gYi hg _]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ * _ = _
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum]

lemma YA_meas (A : Finset (s.alg b).C) : Measurable (YA b g A) := by
  have h1 : Measurable fun q : ((s.alg b).C → Yc) × E3 => (g : E3 → ℝ) q.2 * ((∑ c ∈ A, s.D.Ic s.L c.1 (q.1 c).1 : Sm) : E3 → ℝ) q.2 := by
    have h2 : Measurable fun q : ((s.alg b).C → Yc) × E3 => ((∑ c ∈ A, s.D.Ic s.L c.1 (q.1 c).1 : Sm), q.2) :=
      (Finset.measurable_sum _ fun c _ => (s.D.Ic_meas c.1).comp (measurable_fst.comp ((measurable_pi_apply c).comp measurable_fst))).prodMk measurable_snd
    exact ((sm_m g).comp measurable_snd).mul (joint_meas.comp h2)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- 条件配分函数，外场任意。 -/
theorem Zm2 {S : Strat (s.alg b).C} (hS : S.nxt = (s.alg b).nxt) (σ τ : (s.alg b).C → Yc) (b' : Sm) :
    (∫⋯∫⁻_(Ef S σ)ᶜ, (fun τ => ENNReal.ofReal (v.κc * v.Gu (b' + ∑ c, s.D.Ic s.L c.1 (τ c).1))) ∂fun _ => γY) τ =
      ENNReal.ofReal (v.κc * v.B.Zi (Ωf S σ) v.V0 s.J (b' + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (τ c).1)) := by
  obtain ⟨S', h1, h2, _⟩ := Zi_Zg v.B v.hN (Ωf S σ) v.V0 (fun _ => 0)
  have hm : Measurable fun φ => v.κc * v.Gu φ := v.Gu_meas.const_mul _
  have h3 := lm_Zg (D := s.D) (s.alg b) rfl (lev_Ω (Ef S σ) σ) (E := Ef S σ) (fun c => ⟨fun h => fin_ex hS h, fun h => stop_all hS h⟩)
    (fun j hj => by
      by_contra h
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h
      have := Om_le s.odd.pos (by omega) ha
      omega)
    (fun i a hi h => by
      have h4 : par s.L a ∈ Ωf S σ (i + 1) := by
        by_contra h5
        exact h ⟨a, fun k => by rw [sub_self, abs_zero]; positivity, h5⟩
      refine s.mem_Cl.2 ⟨hi.le, fun k => ?_⟩
      have h5 := VB.child_Q b h4 k
      have h6 := s.hM; have h7 := s.hMc
      have := abs_nonneg (a k)
      show |a k| ≤ _
      omega) (S := S') h1 (G := fun φ => v.κc * v.Gu φ) hm
    (fun φ => (mul_pos v.κ0 (v.Gu_pos φ)).le) (M := 1) (fun φ => by
      rw [abs_of_pos (mul_pos v.κ0 (v.Gu_pos φ))]; exact v.κ1 φ) b' τ
  refine h3.trans (congrArg _ ?_)
  have h4 := Zg_add s.D (L := s.L) (S := S') v.Gu_meas v.Gu_bd v.Gu_meas v.Gu_bd v.κc 0 s.J (b' + ∑ c ∈ Ef S σ, s.D.Ic s.L c.1 (τ c).1)
  simp only [zero_mul, add_zero] at h4
  rw [h2 s.J]
  exact h4

/-- 方差。 -/
lemma wv_sum (A : Finset (s.alg b).C) : ∑ c ∈ A, ‖wv b hg c‖ ^ 2 ≤ ‖s.D.Fs hg‖ ^ 2 := by
  have hF : ∀ c : (s.alg b).C, ‖wv b hg c‖ ^ 2 = ∫ p in cel s.L c.1, (s.D.Fs hg : ℝ × E3 → ℝ) p * (s.D.Fs hg : ℝ × E3 → ℝ) p := fun c => by
    rw [wv, lsv_norm, ← real_inner_self_eq_norm_sq, vA_inner2, vA_inner]
  have hi : Integrable (fun p => (s.D.Fs hg : ℝ × E3 → ℝ) p * (s.D.Fs hg : ℝ × E3 → ℝ) p) (volume : Measure (ℝ × E3)) := (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [Finset.sum_congr rfl fun c _ => hF c, cell_un A hi, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine (setIntegral_le_integral hi (ae_of_all _ fun p => mul_self_nonneg _)).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p => ?_)))
  show _ = ⟪_, _⟫
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]

/-- **条件指数矩。** -/
theorem cexp (S : SM v) (hN : 2 ≤ s.N) (σ : (s.alg b).C → Yc) {G : Blk → ℝ} (hG : GQ s (fin' (St b (K0 s)) σ) g G) (ha : ∀ Q ∈ fin' (St b (K0 s)) σ, 1 ≤ Q.lev → aQ s G Q ≤ 1) :
    (∫⋯∫⁻_(Ef (St b (K0 s)) σ)ᶜ, (fun τ => ENNReal.ofReal (Real.exp (YA b g (Ef (St b (K0 s)) σ)ᶜ τ)) * v.W0 b τ) ∂fun _ => γY) σ ≤
      ENNReal.ofReal (Real.exp (‖s.D.Fs hg‖ ^ 2 / 2 + cU v * ∑ Q ∈ (fin' (St b (K0 s)) σ).filter (fun Q => 1 ≤ Q.lev), aQ s G Q)) * Zm (v.W0 b) (Ef (St b (K0 s)) σ) σ := by
  set E := Ef (St b (K0 s)) σ with hE
  set w : (s.alg b).C → LS := wv b hg with hw
  have hWm : Measurable (v.W0 b) := (v.W0_wt b).meas
  set N : ℝ := ∑ c ∈ Eᶜ, ‖w c‖ ^ 2 with hNd
  have hdom : ∀ c : (s.alg b).C, ∀ᵐ ξ ∂(stdγ ℕ), ξ ∈ (s.D.GG s.L c.1).Dom := fun c => (s.D.GG s.L c.1).ae_Dom
  -- 换成线性泛函
  have h1 : (∫⋯∫⁻_Eᶜ, (fun τ => ENNReal.ofReal (Real.exp (YA b g Eᶜ τ)) * v.W0 b τ) ∂fun _ => γY) σ =
      ENNReal.ofReal (Real.exp (N / 2)) * (∫⋯∫⁻_Eᶜ, (fun τ => ENNReal.ofReal (Real.exp (lw w Eᶜ τ)) * v.W0 b τ) ∂fun _ => γY) σ := by
    have e1 : ENNReal.ofReal (Real.exp (N / 2)) * (∫⋯∫⁻_Eᶜ, (fun τ => ENNReal.ofReal (Real.exp (lw w Eᶜ τ)) * v.W0 b τ) ∂fun _ => γY) σ =
        (∫⋯∫⁻_Eᶜ, (fun τ => ENNReal.ofReal (Real.exp (N / 2)) * (ENNReal.ofReal (Real.exp (lw w Eᶜ τ)) * v.W0 b τ)) ∂fun _ => γY) σ := by
      unfold lmarginal; exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    rw [e1]
    refine lm_congr_ae (p := fun c ξ => ∫ x, (g : E3 → ℝ) x * (s.D.Ic s.L c.1 ξ : E3 → ℝ) x = (w c).lin ξ) (fun c _ => s.D.cell_int s.odd.pos c.1 hg) fun τ hτ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    rw [YA_sum hg, Finset.sum_congr rfl hτ, lw, Finset.sum_sub_distrib, ← Finset.sum_div]; ring
  have h2 := cm_lm w Eᶜ hWm σ
  have h3 : (∫⋯∫⁻_Eᶜ, (fun τ => v.W0 b (sh w Eᶜ τ)) ∂fun _ => γY) σ =
      (∫⋯∫⁻_Eᶜ, (fun τ => ENNReal.ofReal (v.κc * v.Gu ((b + sF b σ hg) + ∑ c, s.D.Ic s.L c.1 (τ c).1))) ∂fun _ => γY) σ := by
    refine lm_congr_ae (p := fun c ξ => ξ ∈ (s.D.GG s.L c.1).Dom) (fun c _ => hdom c) fun τ hτ => ?_
    have e2 : ∀ c : (s.alg b).C, s.D.Ic s.L c.1 (sh w Eᶜ τ c).1 = s.D.Ic s.L c.1 (τ c).1 + if c ∈ Eᶜ then s.D.tc s.L hg c.1 else 0 := fun c => by
      by_cases hc : c ∈ Eᶜ
      · rw [sh, if_pos hc, if_pos hc]
        exact ((s.D.GG s.L c.1).I_add (hτ c hc) ((s.D.GG s.L c.1).co_mem _)).trans (congrArg _ ((s.D.GG s.L c.1).I_co _))
      · rw [sh, if_neg hc, if_neg hc, add_zero]
    rw [VB.W0, Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    congr 3
    show b + (_ + sF b σ hg) = b + sF b σ hg + _
    abel
  have h4 := Zm2 (v := v) (S := St b (K0 s)) rfl σ σ (b + sF b σ hg)
  have h5 := v.Zm_val b (S := St b (K0 s)) rfl σ σ
  obtain ⟨r1, r2, r3⟩ := ratio hg S hN hG (t := 1) (fun Q hQ hk => by rw [abs_one, one_mul]; exact ha Q hQ hk)
  rw [abs_one, one_mul, one_smul] at r3
  rw [one_smul] at r1
  have e6 : b + sF b σ hg + ∑ c ∈ E, s.D.Ic s.L c.1 (σ c).1 = Ph b (K0 s) σ + sF b σ hg := by
    show _ = b + ∑ c ∈ E, s.D.Ic s.L c.1 (σ c).1 + _
    abel
  rw [e6] at h4
  have e7 : b + ∑ c ∈ E, s.D.Ic s.L c.1 (σ c).1 = Ph b (K0 s) σ := rfl
  rw [e7] at h5
  rw [h1, ← h2, h3, h4, h5, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set Z1 := v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J (Ph b (K0 s) σ + sF b σ hg)
  set Z2 := v.B.Zi (Ωf (St b (K0 s)) σ) v.V0 s.J (Ph b (K0 s) σ)
  set U := cU v * ∑ Q ∈ (fin' (St b (K0 s)) σ).filter (fun Q => 1 ≤ Q.lev), aQ s G Q
  have h6 : Z1 ≤ Real.exp U * Z2 := by
    rw [← Real.log_le_log_iff r1 (by positivity), Real.log_mul (Real.exp_pos _).ne' r2.ne', Real.log_exp]; linarith
  have h7 : N ≤ ‖s.D.Fs hg‖ ^ 2 := wv_sum hg _
  have hκ := v.κ0
  calc Real.exp (N / 2) * (v.κc * Z1) ≤ Real.exp (‖s.D.Fs hg‖ ^ 2 / 2) * (v.κc * (Real.exp U * Z2)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

end

end FC

end Flow

end ConformalPhi4
