/-
命题 15.5 的具体框架：场空间、块上的 `C²` 半范数与调节子、活动度的范数、每一层的涨落场。

* `Fld`：场的线性空间 `𝔽`；对每个（各层的）块 `x`，`p x` 是以 `x` 的边长为单位的 `C²` 半范数除以 `h`，
  `Q x = κ Σ_{1≤|β|≤σ} ‖∂^β φ‖²_{L²(x)}`，`A x = α ‖φ‖²_{L²(x)}`。`G x = e^{Q x}` 是调节子 `G_κ`，
  `Gh x ζ φ` 是附录 B 的 `Ĝ_{κ,α}(x, ζ, φ)`。`Q`、`A` 是二次型，这里只用到凸性。
* `Bd X a A`：`a` 只依赖 `X` 上的场，沿二维仿射子空间六次连续可导，范数 `≤ A`。范数是 [2] 的 `‖·‖_{h, G_κ}` 中不超过六阶、
  同一方向的部分，所以 [2] 的上界蕴涵这里的上界。
* `Noise i`：第 `i` 层的涨落场，写成独立、对称的胞腔之和，有限程。
-/
import ConformalPhi4.FunBound
import ConformalPhi4.NumI2
import ConformalPhi4.ParamInt
import ConformalPhi4.JetK
import ConformalPhi4.Polar
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.Convex.Function
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK

/-- 场空间与块上的半范数、调节子。 -/
structure Fld (𝔽 : Type*) [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] (L : ℕ) where
  /-- `C²` 半范数除以 `h` -/
  p : Blk → Seminorm ℝ 𝔽
  p_up : ∀ x φ, p x φ ≤ p (up (L := L) x) φ
  /-- 调节子的指数 -/
  Q : Blk → 𝔽 → ℝ
  /-- `L²` 项 -/
  A : Blk → 𝔽 → ℝ
  Q_nonneg : ∀ x φ, 0 ≤ Q x φ
  A_nonneg : ∀ x φ, 0 ≤ A x φ
  Q_cvx : ∀ x, ConvexOn ℝ Set.univ (Q x)
  A_cvx : ∀ x, ConvexOn ℝ Set.univ (A x)
  Q_loc : ∀ x φ ψ, p x (φ - ψ) = 0 → Q x φ = Q x ψ
  A_loc : ∀ x φ ψ, p x (φ - ψ) = 0 → A x φ = A x ψ
  Q_meas : ∀ x, Measurable (Q x)
  A_meas : ∀ x, Measurable (A x)

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}

namespace Fld

variable (F : Fld 𝔽 L)

/-- 调节子 `G_κ`。 -/
noncomputable def G (x : Blk) (φ : 𝔽) : ℝ := Real.exp (F.Q x φ)

/-- `Ĝ_{κ,α}(x, ζ, φ)`。 -/
noncomputable def Gh (x : Blk) (ζ φ : 𝔽) : ℝ :=
  Real.exp (F.Q x (ζ + φ) + F.Q x φ + F.Q x ζ + F.A x ζ)

lemma one_le_G (x : Blk) (φ : 𝔽) : 1 ≤ F.G x φ := Real.one_le_exp (F.Q_nonneg x φ)

lemma G_pos (x : Blk) (φ : 𝔽) : 0 < F.G x φ := Real.exp_pos _

lemma one_le_Gh (x : Blk) (ζ φ : 𝔽) : 1 ≤ F.Gh x ζ φ := Real.one_le_exp (by
  have := F.Q_nonneg x (ζ + φ); have := F.Q_nonneg x φ; have := F.Q_nonneg x ζ
  have := F.A_nonneg x ζ; positivity)

lemma G_le_Gh (x : Blk) (ζ φ : 𝔽) : F.G x (ζ + φ) ≤ F.Gh x ζ φ := Real.exp_le_exp.2 (by
  have := F.Q_nonneg x φ; have := F.Q_nonneg x ζ; have := F.A_nonneg x ζ; linarith)

lemma prod_G_nonneg (X : Finset Blk) (φ : 𝔽) : 0 ≤ ∏ x ∈ X, F.G x φ :=
  prod_nonneg fun x _ => (F.G_pos x φ).le

lemma prod_G_mono {X Y : Finset Blk} (h : X ⊆ Y) (φ : 𝔽) : ∏ x ∈ X, F.G x φ ≤ ∏ x ∈ Y, F.G x φ :=
  prod_le_prod_of_subset_of_one_le h (fun x _ => (F.G_pos x φ).le) fun x _ _ => F.one_le_G x φ

lemma G_loc {x : Blk} {φ ψ : 𝔽} (h : F.p x (φ - ψ) = 0) : F.G x φ = F.G x ψ := by
  rw [G, G, F.Q_loc x φ ψ h]

/-- 泛函只依赖 `X` 上的场，可测，沿二维的仿射子空间 `nj` 次连续可导。 -/
structure Nice (X : Finset Blk) (a : 𝔽 → ℝ) : Prop where
  loc : ∀ φ ψ, (∀ x ∈ X, F.p x (φ - ψ) = 0) → a φ = a ψ
  meas : Measurable a
  sm : ∀ φ (T : ℝ × ℝ →ₗ[ℝ] 𝔽), ContDiff ℝ nj fun q : ℝ × ℝ => ((a (φ + T q) : ℝ) : ℂ)

/-- 活动度的范数的界。 -/
def Bd (X : Finset Blk) (a : 𝔽 → ℝ) (A : ℝ) : Prop :=
  F.Nice X a ∧ ∀ φ f, (∀ x ∈ X, F.p x f ≤ 1) →
    J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ A * ∏ x ∈ X, F.G x φ

variable {F}

/-- 沿直线 `nj` 次连续可导。 -/
lemma Nice.d2 {X : Finset Blk} {a : 𝔽 → ℝ} (h : F.Nice X a) (φ f : 𝔽) (t : ℝ) :
    D2at (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) t := by
  have h1 := (h.sm φ ((LinearMap.toSpanSingleton ℝ 𝔽 f).comp (LinearMap.fst ℝ ℝ ℝ))).comp
    (contDiff_prodMk_left (0 : ℝ))
  exact smooth_iff.1 h1 t

lemma Nice.mono {X Y : Finset Blk} {a : 𝔽 → ℝ} (h : F.Nice X a) (hXY : X ⊆ Y) : F.Nice Y a :=
  ⟨fun φ ψ h1 => h.loc φ ψ fun x hx => h1 x (hXY hx), h.meas, h.sm⟩

lemma nice_const (X : Finset Blk) (c : ℝ) : F.Nice X fun _ => c :=
  ⟨fun _ _ _ => rfl, measurable_const, fun _ _ => contDiff_const⟩

lemma Nice.add {X : Finset Blk} {a b : 𝔽 → ℝ} (ha : F.Nice X a) (hb : F.Nice X b) :
    F.Nice X fun φ => a φ + b φ :=
  ⟨fun φ ψ h => by rw [ha.loc φ ψ h, hb.loc φ ψ h], ha.meas.add hb.meas, fun φ T => by
    simpa only [Complex.ofReal_add] using (ha.sm φ T).add (hb.sm φ T)⟩

lemma Nice.mul {X : Finset Blk} {a b : 𝔽 → ℝ} (ha : F.Nice X a) (hb : F.Nice X b) :
    F.Nice X fun φ => a φ * b φ :=
  ⟨fun φ ψ h => by rw [ha.loc φ ψ h, hb.loc φ ψ h], ha.meas.mul hb.meas, fun φ T => by
    simpa only [Complex.ofReal_mul] using (ha.sm φ T).mul (hb.sm φ T)⟩

lemma Nice.neg {X : Finset Blk} {a : 𝔽 → ℝ} (ha : F.Nice X a) : F.Nice X fun φ => -a φ := by
  simpa only [neg_one_mul] using (nice_const X (-1)).mul ha

lemma Nice.sub {X : Finset Blk} {a b : 𝔽 → ℝ} (ha : F.Nice X a) (hb : F.Nice X b) :
    F.Nice X fun φ => a φ - b φ := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

lemma Nice.sum {β : Type*} (s : Finset β) {X : Finset Blk} {a : β → 𝔽 → ℝ}
    (h : ∀ i ∈ s, F.Nice X (a i)) : F.Nice X fun φ => ∑ i ∈ s, a i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nice_const X 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Nice.prod {β : Type*} (s : Finset β) {X : Finset Blk} {a : β → 𝔽 → ℝ}
    (h : ∀ i ∈ s, F.Nice X (a i)) : F.Nice X fun φ => ∏ i ∈ s, a i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nice_const X 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Nice.exp {X : Finset Blk} {a : 𝔽 → ℝ} (ha : F.Nice X a) : F.Nice X fun φ => Real.exp (a φ) :=
  ⟨fun φ ψ h => by rw [ha.loc φ ψ h], ha.meas.exp, fun φ T => by
    simpa only [Complex.ofReal_exp] using (ha.sm φ T).cexp⟩

/-- 沿直线在 `t` 处的射流。 -/
lemma J_line (a : 𝔽 → ℝ) (φ f : 𝔽) (t : ℝ) :
    J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) t =
      J (fun s : ℝ => ((a ((φ + t • f) + s • f) : ℝ) : ℂ)) 0 := by
  set g : ℝ → ℂ := fun s => ((a (φ + s • f) : ℝ) : ℂ) with hg
  have h1 : (fun s : ℝ => ((a ((φ + t • f) + s • f) : ℝ) : ℂ)) = fun s => g (t + s) := by
    funext s; simp only [hg, add_smul, add_assoc]
  rw [h1, J, J, JetN.Jn_shift, add_zero]

lemma Bd.line {X : Finset Blk} {a : 𝔽 → ℝ} {A : ℝ} (h : F.Bd X a A) {f : 𝔽}
    (hf : ∀ x ∈ X, F.p x f ≤ 1) (φ : 𝔽) (t : ℝ) :
    J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) t ≤ A * ∏ x ∈ X, F.G x (φ + t • f) := by
  rw [J_line]; exact h.2 _ f hf

lemma Bd.val {X : Finset Blk} {a : 𝔽 → ℝ} {A : ℝ} (h : F.Bd X a A) (φ : 𝔽) :
    |a φ| ≤ A * ∏ x ∈ X, F.G x φ := by
  have h1 := h.2 φ 0 fun x _ => by rw [map_zero]; exact zero_le_one
  have h2 := (norm_le_J _ _).trans h1
  simpa using h2

/-- 范数的抽象性质成立。 -/
theorem normSys (F : Fld 𝔽 L) : NormSys F.Bd where
  zero := fun X => ⟨nice_const X 0, fun φ f _ => by simp⟩
  one := ⟨nice_const ∅ 1, fun φ f _ => by simp⟩
  add := fun {X a b A B} ha hb => ⟨ha.1.add hb.1, fun φ f hf => by
    have h1 := J_add_le (ha.1.d2 φ f 0) (hb.1.d2 φ f 0)
    simp only [Pi.add_apply, Complex.ofReal_add]
    rw [add_mul]
    exact h1.trans (add_le_add (ha.2 φ f hf) (hb.2 φ f hf))⟩
  smul := fun {X a A} c ha => ⟨(nice_const X c).mul ha.1, fun φ f hf => by
    have h1 := J_smul_le (c : ℂ) (ha.1.d2 φ f 0)
    simp only [Complex.ofReal_mul]
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (ha.2 φ f hf) (abs_nonneg c))⟩
  mono := fun {X a A B} ha hAB => ⟨ha.1, fun φ f hf => (ha.2 φ f hf).trans
    (mul_le_mul_of_nonneg_right hAB (F.prod_G_nonneg X φ))⟩
  mul := fun {X Y a b A B} hXY ha hb => by
    classical
    refine ⟨(ha.1.mono subset_union_left).mul (hb.1.mono subset_union_right), fun φ f hf => ?_⟩
    have h1 := J_mul_le (ha.1.d2 φ f 0) (hb.1.d2 φ f 0)
    simp only [Pi.mul_apply, Complex.ofReal_mul]
    rw [prod_union hXY]
    calc _ ≤ _ := h1
      _ ≤ (A * ∏ x ∈ X, F.G x φ) * (B * ∏ x ∈ Y, F.G x φ) :=
          mul_le_mul (ha.2 φ f fun x hx => hf x (mem_union_left _ hx))
            (hb.2 φ f fun x hx => hf x (mem_union_right _ hx)) (J_nonneg _ _)
            ((J_nonneg _ _).trans (ha.2 φ f fun x hx => hf x (mem_union_left _ hx)))
      _ = _ := by ring

/-! ### 凸性 -/

lemma cvx_mid {q : 𝔽 → ℝ} (h : ConvexOn ℝ Set.univ q) (w y : 𝔽) :
    2 * q w ≤ q (w + y) + q (w - y) := by
  have h1 := h.2 (Set.mem_univ (w + y)) (Set.mem_univ (w - y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 : (1 / 2 : ℝ) • (w + y) + (1 / 2 : ℝ) • (w - y) = w := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ w, smul_smul]; norm_num
  rw [h2] at h1
  simp only [smul_eq_mul] at h1; linarith

lemma cvx_line {q : 𝔽 → ℝ} (h : ConvexOn ℝ Set.univ q) (a f : 𝔽) {t₀ t : ℝ} (ht : |t - t₀| < 1) :
    q (a + t • f) ≤ (1 - (t - t₀ + 1) / 2) * q (a + (t₀ - 1) • f) +
      (t - t₀ + 1) / 2 * q (a + (t₀ + 1) • f) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have h3 := h.2 (Set.mem_univ (a + (t₀ - 1) • f)) (Set.mem_univ (a + (t₀ + 1) • f))
    (by linarith : 0 ≤ 1 - (t - t₀ + 1) / 2) (by linarith : 0 ≤ (t - t₀ + 1) / 2) (by ring)
  have h4 : (1 - (t - t₀ + 1) / 2) • (a + (t₀ - 1) • f) + ((t - t₀ + 1) / 2) • (a + (t₀ + 1) • f) =
      a + t • f := by module
  rw [h4] at h3; simpa only [smul_eq_mul] using h3

/-- `∏_{x ∈ X} Ĝ` 的指数。 -/
noncomputable def E (F : Fld 𝔽 L) (X : Finset Blk) (ζ φ : 𝔽) : ℝ :=
  ∑ x ∈ X, (F.Q x (ζ + φ) + F.Q x φ + F.Q x ζ + F.A x ζ)

lemma prod_Gh (X : Finset Blk) (ζ φ : 𝔽) : ∏ x ∈ X, F.Gh x ζ φ = Real.exp (F.E X ζ φ) := by
  rw [E, Real.exp_sum]; rfl

lemma E_mid (X : Finset Blk) (w y φ : 𝔽) :
    2 * F.E X w φ ≤ F.E X (w + y) φ + F.E X (w - y) φ := by
  rw [E, E, E, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h1 := cvx_mid (F.Q_cvx x) (w + φ) y
  have h2 := cvx_mid (F.Q_cvx x) w y
  have h3 := cvx_mid (F.A_cvx x) w y
  rw [show w + φ + y = w + y + φ by abel, show w + φ - y = w - y + φ by abel] at h1
  linarith

lemma E_line (X : Finset Blk) (ζ φ f : 𝔽) {t₀ t : ℝ} (ht : |t - t₀| < 1) :
    Real.exp (F.E X ζ (φ + t • f)) ≤
      Real.exp (F.E X ζ (φ + (t₀ - 1) • f)) + Real.exp (F.E X ζ (φ + (t₀ + 1) • f)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  set s := (t - t₀ + 1) / 2 with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have h3 : F.E X ζ (φ + t • f) ≤
      (1 - s) * F.E X ζ (φ + (t₀ - 1) • f) + s * F.E X ζ (φ + (t₀ + 1) • f) := by
    rw [E, E, E, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h4 := cvx_line (F.Q_cvx x) (ζ + φ) f ht
    have h5 := cvx_line (F.Q_cvx x) φ f ht
    simp only [add_assoc] at h4 h5 ⊢
    rw [← hs] at h4 h5
    linarith
  have h6 : F.E X ζ (φ + t • f) ≤ max (F.E X ζ (φ + (t₀ - 1) • f)) (F.E X ζ (φ + (t₀ + 1) • f)) := by
    refine h3.trans ?_
    have h7 := le_max_left (F.E X ζ (φ + (t₀ - 1) • f)) (F.E X ζ (φ + (t₀ + 1) • f))
    have h8 := le_max_right (F.E X ζ (φ + (t₀ - 1) • f)) (F.E X ζ (φ + (t₀ + 1) • f))
    nlinarith
  rcases le_max_iff.1 h6 with h7 | h7
  · exact (Real.exp_le_exp.2 h7).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 h7).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

lemma E_loc {X : Finset Blk} {ζ ζ' : 𝔽} (h : ∀ x ∈ X, F.p x (ζ - ζ') = 0) (φ : 𝔽) :
    F.E X ζ φ = F.E X ζ' φ := by
  refine sum_congr rfl fun x hx => ?_
  rw [F.Q_loc x ζ ζ' (h x hx), F.A_loc x ζ ζ' (h x hx),
    F.Q_loc x (ζ + φ) (ζ' + φ) (by rw [add_sub_add_right_eq_sub]; exact h x hx)]

lemma E_meas [MeasurableAdd₂ 𝔽] (X : Finset Blk) : Measurable fun q : 𝔽 × 𝔽 => F.E X q.1 q.2 := by
  refine Finset.measurable_sum _ fun x _ => ?_
  exact ((((F.Q_meas x).comp (measurable_fst.add measurable_snd)).add
    ((F.Q_meas x).comp measurable_snd)).add ((F.Q_meas x).comp measurable_fst)).add
    ((F.A_meas x).comp measurable_fst)

lemma E_meas_left [MeasurableAdd₂ 𝔽] (X : Finset Blk) (φ : 𝔽) : Measurable fun ζ : 𝔽 => F.E X ζ φ := by
  refine Finset.measurable_sum _ fun x _ => ?_
  have h1 : Measurable fun ζ : 𝔽 => F.Q x (ζ + φ) := (F.Q_meas x).comp (measurable_id.add_const φ)
  exact ((h1.add measurable_const).add (F.Q_meas x)).add (F.A_meas x)

end Fld

end Flow

end ConformalPhi4
