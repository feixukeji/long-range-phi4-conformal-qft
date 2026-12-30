/-
最粗的场：`τ > T` 的噪声产生的光滑高斯场（乘以截断 `χ`）。
-/
import ConformalPhi4.NoiseSm

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal

lemma ex_bdd {χ : Sm} (h : Cs χ) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ Bdd univ n A 1 χ := by
  have h1 : ∀ l, 0 ≤ (CD.ex_sup (pw_cpt h l)).choose := fun l => (CD.ex_sup (pw_cpt h l)).choose_spec.1
  refine ⟨∑ l ∈ wds n, (CD.ex_sup (pw_cpt h l)).choose, Finset.sum_nonneg fun l _ => h1 l, fun l hl x _ => ?_⟩
  rw [one_pow, mul_one]
  exact ((CD.ex_sup (pw_cpt h l)).choose_spec.2 x).trans (Finset.single_le_sum (f := fun l => (CD.ex_sup (pw_cpt h l)).choose) (fun l _ => h1 l) (mem_wds.2 hl))

/-- 在开集上相等的场，各阶导数也相等。 -/
lemma pw_congr_on' {U : Set E3} (hU : IsOpen U) {f g : Sm} (h : ∀ x ∈ U, (f : E3 → ℝ) x = (g : E3 → ℝ) x) (l : List (Fin 3)) :
    ∀ x ∈ U, (pw l f : E3 → ℝ) x = (pw l g : E3 → ℝ) x := fun x hx => by
  have h1 := pw_loc hU (f := f - g) (fun y hy => by show (f : E3 → ℝ) y - (g : E3 → ℝ) y = 0; rw [h y hy, sub_self]) l x hx
  rw [map_sub] at h1
  exact sub_eq_zero.1 h1

namespace CD

variable (D : CD)

/-- 截断的数据。 -/
structure Cof where
  χ : Sm
  R : ℝ
  R0 : 1 ≤ R
  χs : ∀ x : E3, R < ‖x‖ → (χ : E3 → ℝ) x = 0
  T : ℝ
  T1 : 1 ≤ T

variable {D} (K : Cof)

lemma Cof.cpt : Cs K.χ := HasCompactSupport.intro (isCompact_closedBall (0 : E3) K.R) fun x hx => K.χs x (by
  rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)

/-- `χ` 的 `n` 阶导数的界。 -/
noncomputable def Cof.A (n : ℕ) : ℝ := (ex_bdd K.cpt n).choose
lemma Cof.A_spec (n : ℕ) : 0 ≤ K.A n ∧ Bdd univ n (K.A n) 1 K.χ := (ex_bdd K.cpt n).choose_spec

variable (D)

open Classical in
/-- 核的函数族。 -/
noncomputable def Sb (p : ℝ × E3) : Sm := if K.T < p.1 then ml K.χ (shf p.2 (D.S p.1)) else 0

/-- 常数。 -/
noncomputable def cb (l : List (Fin 3)) : ℝ := K.A l.length * (∑ l' ∈ wds l.length, D.cS l') * 2 ^ l.length

lemma cb_nonneg (l : List (Fin 3)) : 0 ≤ D.cb K l :=
  mul_nonneg (mul_nonneg (K.A_spec _).1 (Finset.sum_nonneg fun _ _ => D.cS_nonneg _)) (by positivity)

open Classical in
/-- 控制函数。 -/
noncomputable def gb (l : List (Fin 3)) (p : ℝ × E3) : ℝ := if K.T < p.1 ∧ ‖p.2‖ ≤ K.R + p.1 then D.cb K l * p.1 ^ (-(D.Δ + 2)) else 0

lemma Sb_zero {p : ℝ × E3} (hp : K.T < p.1) (h : K.R + p.1 < ‖p.2‖) : ml K.χ (shf p.2 (D.S p.1)) = 0 := by
  have hT := K.T1
  ext x
  show (K.χ : E3 → ℝ) x * (D.S p.1 : E3 → ℝ) (x - p.2) = 0
  by_cases hx : K.R < ‖x‖
  · rw [K.χs x hx, zero_mul]
  · have h1 := norm_sub_norm_le p.2 x
    have h2 := D.S_supp (τ := p.1) (by linarith) (x := x - p.2) (by rw [← norm_neg, neg_sub]; push Not at hx; linarith) []
    rw [pw_nil] at h2; rw [h2, mul_zero]

lemma Sb_bd (l : List (Fin 3)) (p : ℝ × E3) (x : E3) : |(pw l (D.Sb K p) : E3 → ℝ) x| ≤ D.gb K l p := by
  have hT := K.T1
  unfold Sb gb
  by_cases h : K.T < p.1
  · rw [if_pos h]
    have hp : 0 < p.1 := by linarith
    by_cases h2 : ‖p.2‖ ≤ K.R + p.1
    · rw [if_pos ⟨h, h2⟩]
      have h3 : Bdd univ l.length ((∑ l' ∈ wds l.length, D.cS l') * p.1 ^ (-(D.Δ + 2))) 1 (shf p.2 (D.S p.1)) := fun m hm y _ => by
        rw [pw_shf, shf_apply, one_pow, mul_one]
        refine (D.S_big m hp _).trans (mul_le_mul (Finset.single_le_sum (f := D.cS) (fun _ _ => D.cS_nonneg _) (mem_wds.2 hm)) ?_ (by positivity) (Finset.sum_nonneg fun _ _ => D.cS_nonneg _))
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by have : (0 : ℝ) ≤ m.length := Nat.cast_nonneg _
                                                                 linarith)
      have h4 := Bdd.mul (K.A_spec l.length).1 (mul_nonneg (Finset.sum_nonneg fun _ _ => D.cS_nonneg _) (by positivity)) zero_le_one zero_le_one (K.A_spec l.length).2 h3 l le_rfl x (mem_univ _)
      refine h4.trans (le_of_eq ?_)
      unfold cb; norm_num; ring
    · rw [if_neg fun h' => h2 h'.2, D.Sb_zero K h (not_le.1 h2), map_zero]; simp
  · rw [if_neg h, if_neg fun h' => h h'.1, map_zero]; simp

lemma pw_Sb_meas (l : List (Fin 3)) (x : E3) : Measurable fun p => (pw l (D.Sb K p) : E3 → ℝ) x := by
  -- 作为差商的极限
  have h0 : ∀ x, Measurable fun p => (D.Sb K p : E3 → ℝ) x := fun x => by
    have e : (fun p => (D.Sb K p : E3 → ℝ) x) = fun p => (K.χ : E3 → ℝ) x * D.kT K.T [] x p := by
      funext p; unfold Sb kT
      by_cases h : K.T < p.1
      · rw [if_pos h, indicator_of_mem (show p ∈ {p : ℝ × E3 | K.T < p.1} from h), kS, if_pos (by linarith [K.T1])]; rfl
      · rw [if_neg h, indicator_of_notMem (show p ∉ {p : ℝ × E3 | K.T < p.1} from h), mul_zero]; rfl
    rw [e]; exact ((D.kS_meas [] x).indicator (gtT_meas K.T)).const_mul _
  exact (pw_joint l).comp ((meas_iff.2 h0).prodMk measurable_const)

lemma gb_mem (l : List (Fin 3)) : MemLp (D.gb K l) 2 (volume : Measure (ℝ × E3)) := by
  have hT := K.T1
  have hT0 : 0 < K.T := by linarith
  have hR := K.R0
  have hΔ := D.hΔ
  have hset : MeasurableSet {p : ℝ × E3 | K.T < p.1 ∧ ‖p.2‖ ≤ K.R + p.1} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_snd.norm (measurable_const.add measurable_fst))
  have hm : Measurable (D.gb K l) := Measurable.ite hset ((measurable_fst.pow_const _).const_mul _) measurable_const
  refine mem_of_sq hm (C := ∫ τ in Ioi K.T, (D.cb K l) ^ 2 * (2 * (K.R + 1)) ^ 3 * τ ^ (-(2 * D.Δ + 1))) ?_
  rw [Measure.volume_eq_prod, lintegral_prod _ ((hm.pow_const 2).ennreal_ofReal).aemeasurable,
    ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by linarith) hT0).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : K.T < τ) => by have : 0 < τ := hT0.trans hτ; positivity), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun τ => ?_
  by_cases hτ : τ ∈ Ioi K.T
  · have hτ0 : 0 < τ := hT0.trans hτ
    have hτ1 : 1 ≤ τ := hT.trans (le_of_lt hτ)
    rw [indicator_of_mem hτ]
    have h1 : ∀ y, ENNReal.ofReal (D.gb K l (τ, y) ^ 2) ≤ (Metric.closedBall (0 : E3) (K.R + τ)).indicator (fun _ => ENNReal.ofReal ((D.cb K l * τ ^ (-(D.Δ + 2))) ^ 2)) y := fun y => by
      unfold gb
      by_cases hy : ‖y‖ ≤ K.R + τ
      · rw [if_pos ⟨hτ, hy⟩, indicator_of_mem (by rwa [Metric.mem_closedBall, dist_zero_right])]
      · rw [if_neg fun h => hy h.2]; simp
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const, Real.volume_pi_closedBall _ (by linarith), Fintype.card_fin, ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : (τ ^ (-(D.Δ + 2))) ^ 2 = τ ^ (-(2 * D.Δ + 1)) * τ⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le, inv_pow, ← Real.rpow_natCast τ 3, ← Real.rpow_neg hτ0.le, ← Real.rpow_add hτ0]; congr 1; push_cast; ring
    have k2 : (2 * (K.R + τ)) ^ 3 ≤ (2 * (K.R + 1)) ^ 3 * τ ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    rw [mul_pow, k1]
    calc D.cb K l ^ 2 * (τ ^ (-(2 * D.Δ + 1)) * τ⁻¹ ^ 3) * (2 * (K.R + τ)) ^ 3 ≤ D.cb K l ^ 2 * (τ ^ (-(2 * D.Δ + 1)) * τ⁻¹ ^ 3) * ((2 * (K.R + 1)) ^ 3 * τ ^ 3) :=
          mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by field_simp
  · rw [indicator_of_notMem hτ]
    have : ∀ y, D.gb K l (τ, y) = 0 := fun y => if_neg fun h => hτ h.1
    simp [this]

lemma dmb : Dm (volume : Measure (ℝ × E3)) (D.Sb K) (D.gb K) where
  meas l x := D.pw_Sb_meas K l x
  dom l := D.gb_mem K l
  bd l p x := D.Sb_bd K l p x

lemma Sb_supp (p : ℝ × E3) (x : E3) (hx : x ∉ Metric.closedBall (0 : E3) K.R) : (D.Sb K p : E3 → ℝ) x = 0 := by
  unfold Sb; split_ifs
  · show (K.χ : E3 → ℝ) x * _ = 0
    rw [K.χs x (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx), zero_mul]
  · rfl

/-- **最粗的场的数据。** -/
noncomputable def GB : GF HW := ⟨fb, fb_par, (D.dmb K).ker (isCompact_closedBall (0 : E3) K.R) fun p x hx => D.Sb_supp K p x hx⟩

lemma kT_mem (T : ℝ) (l : List (Fin 3)) (x : E3) : MemLp (D.kT T l x) 2 (volume : Measure (ℝ × E3)) := (D.kS_mem l x).indicator (gtT_meas T)

/-- 在 `χ = 1` 处，核就是 `k_{l,x}` 在 `τ > T` 上的部分。 -/
theorem GB_k (l : List (Fin 3)) {U : Set E3} (hU : IsOpen U) (h1 : ∀ x ∈ U, (K.χ : E3 → ℝ) x = 1) {x : E3} (hx : x ∈ U) :
    (((D.GB K).K).Dw l).k x = (D.kT_mem K.T l x).toLp := by
  have e : (((D.GB K).K).Dw l).k = (D.dmb K).L l :=
    Dm.ker_Dw (D.dmb K) (isCompact_closedBall (0 : E3) K.R) (fun p x hx => D.Sb_supp K p x hx) l
  rw [e, Dm.L]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun p => ?_)
  show (pw l (D.Sb K p) : E3 → ℝ) x = D.kT K.T l x p
  unfold Sb kT
  by_cases h : K.T < p.1
  · rw [if_pos h, indicator_of_mem (show p ∈ {p : ℝ × E3 | K.T < p.1} from h), kS, if_pos (by linarith [K.T1])]
    rw [pw_congr_on' hU (g := shf p.2 (D.S p.1)) (fun y hy => by rw [ml_apply, h1 y hy, one_mul]) l x hx, pw_shf, shf_apply]
  · rw [if_neg h, indicator_of_notMem (show p ∉ {p : ℝ × E3 | K.T < p.1} from h), map_zero]; rfl

end CD

end FC

end Flow

end ConformalPhi4
