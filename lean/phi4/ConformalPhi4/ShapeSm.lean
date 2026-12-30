/-
具体泛函 `T θ` 沿二维仿射子空间光滑，从而满足 `Nice`。
-/
import ConformalPhi4.PairPot
import ConformalPhi4.SmInt

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace PolFun

lemma IsPol.smooth {ι : Type*} [Fintype ι] {Φ : (ι → ℂ) → ℂ} (h : IsPol Φ) (n : ℕ) : ContDiff ℝ n Φ := by
  induction h with
  | const c => exact contDiff_const
  | proj i => exact contDiff_apply ℝ ℂ i
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2

end PolFun

namespace Flow

open Tiling JetN PolFun

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}

/-- 沿直线与沿二维子空间都光滑时，`NiceN` 给出 `Nice`。 -/
lemma Fld.NiceN.nice {F : Fld 𝔽 L} {n : ℕ} {X : Finset Blk} {a : 𝔽 → ℝ} (h : F.NiceN n X a)
    (hs : ∀ φ (T : ℝ × ℝ →ₗ[ℝ] 𝔽), ContDiff ℝ JetK.nj fun q : ℝ × ℝ => ((a (φ + T q) : ℝ) : ℂ)) :
    F.Nice X a := ⟨h.loc, h.meas, hs⟩

namespace Shape

variable {F : Fld 𝔽 L} {X : Finset Blk} {S : Shape F X} {θ : S.α → S.ι → ℝ} {B : ℝ}

lemma _root_.ConformalPhi4.Flow.Fld.PX_add (F : Fld 𝔽 L) (X : Finset Blk) (φ ψ : 𝔽) :
    F.PX X (φ + ψ) ≤ F.PX X φ + F.PX X ψ := by
  unfold Fld.PX; rw [← sum_add_distrib]; exact sum_le_sum fun x _ => map_add_le_add _ _ _

lemma _root_.ConformalPhi4.Flow.Fld.PX_smul (F : Fld 𝔽 L) (X : Finset Blk) (t : ℝ) (ψ : 𝔽) :
    F.PX X (t • ψ) = |t| * F.PX X ψ := by
  unfold Fld.PX; rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [map_smul_eq_mul, Real.norm_eq_abs]

/-- **沿二维仿射子空间光滑。** -/
theorem sm2 (hθ : S.Adm θ B) (hB : 0 ≤ B) (φ : 𝔽) (T : ℝ × ℝ →ₗ[ℝ] 𝔽) :
    ContDiff ℝ JetK.nj fun q : ℝ × ℝ => ((S.T θ (φ + T q) : ℝ) : ℂ) := by
  classical
  obtain ⟨C, d, hC, hb, -⟩ := S.pol.bds
  -- 坏点
  have hg : ∀ᵐ a ∂S.m, (∀ i φ, |S.e a i φ| ≤ S.cE * ∑ x ∈ X, F.p x φ) ∧ ∀ i, |θ a i| ≤ B :=
    S.e_le.and hθ.bd
  set N : Set S.α := toMeasurable S.m {a | ¬ ((∀ i φ, |S.e a i φ| ≤ S.cE * ∑ x ∈ X, F.p x φ) ∧ ∀ i, |θ a i| ≤ B)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : S.m N = 0 := by rw [hN, measure_toMeasurable]; exact hg
  have hgood : ∀ a, a ∉ N → (∀ i φ, |S.e a i φ| ≤ S.cE * F.PX X φ) ∧ ∀ i, |θ a i| ≤ B := fun a ha => by
    by_contra hc; exact ha (subset_toMeasurable _ _ hc)
  have hcE := S.cE0
  set A : S.α → 𝔽 → ℝ := fun a φ => if a ∈ N then 0 else
    S.κ a * (S.Φ fun i => ((θ a i + S.e a i φ : ℝ) : ℂ)).re with hA
  have hT : ∀ φ, S.T θ φ = ∫ a, A a φ ∂S.m := fun φ => by
    refine integral_congr_ae ?_
    have : ∀ᵐ a ∂S.m, a ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with a ha
    simp only [hA, if_neg ha]
  simp only [hT]
  set W : 𝔽 → ℝ := fun φ => 2 * (C * (1 + (B + S.cE * F.PX X φ + 2 * (S.cE * X.card))) ^ d) with hW
  have hreal : ∀ a φ, (((S.Φ fun i => ((θ a i + S.e a i φ : ℝ) : ℂ)).re : ℝ) : ℂ) =
      S.Φ fun i => ((θ a i + S.e a i φ : ℝ) : ℂ) := fun a φ => by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [← S.pol.conj]; simp only [Complex.conj_ofReal]
  refine Fld.sm_int (F := F) X (a := A) (M := fun a φ => S.κ a * W φ) (fun a φ T => ?_) (fun φ => ?_)
    (fun a φ f hf => ?_) (fun φ T q₀ => ?_) φ T
  · by_cases ha : a ∈ N
    · simp only [hA, if_pos ha]; exact contDiff_const
    · simp only [hA, if_neg ha, Complex.ofReal_mul, hreal]
      refine contDiff_const.mul ((S.pol.smooth _).comp (contDiff_pi.2 fun i => ?_))
      refine Complex.ofRealCLM.contDiff.comp ?_
      simp only [map_add]
      exact contDiff_const.add (contDiff_const.add
        (LinearMap.toContinuousLinearMap ((S.e a i).comp T)).contDiff)
  · refine Measurable.ite hNm measurable_const (S.κm.mul (Complex.measurable_re.comp
      (S.pol.cont.measurable.comp (S.vre_meas hθ.meas φ))))
  · have hW0 : 0 ≤ W φ := by
      have := F.PX_nonneg X φ; positivity
    by_cases ha : a ∈ N
    · simp only [hA, if_pos ha, Complex.ofReal_zero]
      have : JetK.J (fun _ : ℝ => (0 : ℂ)) 0 = 0 := by simpa using JetK.J_const (0 : ℂ) 0
      rw [this]; exact mul_nonneg (S.κ0 a) hW0
    · obtain ⟨g1, g2⟩ := hgood a ha
      set H : ℂ → ℂ := fun z => S.Φ (S.vc θ φ f z a) with hH
      have hHd : Differentiable ℂ H := S.pol.diff.comp
        ((differentiable_const _).add (differentiable_id.smul_const _))
      have hHr : ∀ s : ℝ, ((A a (φ + s • f) : ℝ) : ℂ) = (S.κ a : ℂ) * H s := fun s => by
        simp only [hA, if_neg ha, Complex.ofReal_mul, hreal, hH]
        congr 2; funext i
        simp only [vc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_smul]
        push_cast; ring
      simp only [hHr]
      have hsm : ∀ s, JetK.D2at (fun s : ℝ => H s) s := fun s => (contDiff_ofReal hHd _).contDiffAt
      refine (JetK.J_smul_le _ (hsm 0)).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (S.κ0 a)]
      refine mul_le_mul_of_nonneg_left (Jn_entire hHd (by have := F.PX_nonneg X φ; positivity) (fun z hz => ?_) _) (S.κ0 a)
      refine (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) d) hC)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (pi_norm_le_iff_of_nonneg (add_nonneg hB (mul_nonneg hcE (F.PX_nonneg X φ)))).2 fun i => ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (g2 i) (g1 i φ))
      · rw [norm_smul]
        refine mul_le_mul hz ?_ (norm_nonneg _) (by norm_num)
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hcE (Nat.cast_nonneg _))).2 fun i => ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (g1 i f).trans (mul_le_mul_of_nonneg_left (PX_le_card hf) hcE)
  · set K := F.PX X φ + (‖q₀‖ + 1) * (F.PX X (T (1, 0)) + F.PX X (T (0, 1))) with hK
    have p1 := F.PX_nonneg X (T (1, 0)); have p2 := F.PX_nonneg X (T (0, 1)); have p0 := F.PX_nonneg X φ
    refine ⟨fun a => S.κ a * (2 * (C * (1 + (B + S.cE * K + 2 * (S.cE * X.card))) ^ d)), S.κi.mul_const _,
      fun a q hq => mul_le_mul_of_nonneg_left ?_ (S.κ0 a)⟩
    have h1 : F.PX X (φ + T q) ≤ K := by
      have h6 : T q = q.1 • T (1, 0) + q.2 • T (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
      have h7 : ‖q‖ ≤ ‖q₀‖ + 1 := by
        have := norm_sub_norm_le q q₀
        have h8 := mem_ball_iff_norm.1 hq; linarith
      have h8 : |q.1| ≤ ‖q₀‖ + 1 := (norm_fst_le q).trans h7
      have h9 : |q.2| ≤ ‖q₀‖ + 1 := (norm_snd_le q).trans h7
      have h10 := F.PX_add X φ (T q)
      have h11 := F.PX_add X (q.1 • T (1, 0)) (q.2 • T (0, 1))
      rw [← h6, F.PX_smul, F.PX_smul] at h11
      have := mul_le_mul_of_nonneg_right h8 p1
      have := mul_le_mul_of_nonneg_right h9 p2
      rw [hK]; linarith
    have h2 := F.PX_nonneg X (φ + T q)
    simp only [hW]
    gcongr

/-- **具体泛函满足 `Nice`。** -/
theorem nice2 (hθ : S.Adm θ B) (hB : 0 ≤ B) : F.Nice X (S.T θ) := (nice hθ hB JetK.nj).nice (sm2 hθ hB)

end Shape

namespace FSp

variable {F : Fld 𝔽 L} {E : FSp F}

lemma loc_nice2 {x : Blk} {a : E3 → Fin 6 → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : Coef x a B) :
    F.Nice {x} (E.loc x a) := by
  have h1 : E.loc x a = (E.locS x).T fun y => ext (a y) := funext fun φ => loc_eq x a φ
  rw [h1]; exact Shape.nice2 (ha.adm hB) hB

end FSp

end Flow

end ConformalPhi4
