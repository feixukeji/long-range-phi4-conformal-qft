/-
具体泛函的一般形式：`T θ φ = ∫ κ(a) Φ(θ(a) + e(a) φ) dm(a)`，`Φ` 是实系数多项式，`θ(a)` 是系数，
`e(a) φ` 列出点 `a` 处的场值、导数、差商（对 `φ` 线性）。`V`、`Ṽ`、`Q` 与抽取函数都是这种形式，
两组协方差只改变 `θ`。
-/
import ConformalPhi4.PolFun
import ConformalPhi4.ModelN

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}

/-- 泛函的形状。 -/
structure Shape (F : Fld 𝔽 L) (X : Finset Blk) where
  α : Type
  [mα : MeasurableSpace α]
  m : Measure α
  [sf : SFinite m]
  κ : α → ℝ
  κm : Measurable κ
  κi : Integrable κ m
  κ0 : ∀ a, 0 ≤ κ a
  ι : Type
  [fι : Fintype ι]
  Φ : (ι → ℂ) → ℂ
  pol : IsPol Φ
  e : α → ι → 𝔽 →ₗ[ℝ] ℝ
  em : ∀ i, Measurable fun q : 𝔽 × α => e q.2 i q.1
  cE : ℝ
  cE0 : 0 ≤ cE
  e_le : ∀ᵐ a ∂m, ∀ i φ, |e a i φ| ≤ cE * ∑ x ∈ X, F.p x φ

attribute [instance] Shape.mα Shape.sf Shape.fι

namespace Shape

variable {F : Fld 𝔽 L} {X : Finset Blk} (S : Shape F X)

/-- 场的大小。 -/
noncomputable def _root_.ConformalPhi4.Flow.Fld.PX (F : Fld 𝔽 L) (X : Finset Blk) (φ : 𝔽) : ℝ := ∑ x ∈ X, F.p x φ

lemma _root_.ConformalPhi4.Flow.Fld.PX_nonneg (F : Fld 𝔽 L) (X : Finset Blk) (φ : 𝔽) : 0 ≤ F.PX X φ :=
  sum_nonneg fun x _ => apply_nonneg _ _

/-- 实系数，有界。 -/
structure Adm (θ : S.α → S.ι → ℝ) (B : ℝ) : Prop where
  meas : ∀ i, Measurable fun a => θ a i
  bd : ∀ᵐ a ∂S.m, ∀ i, |θ a i| ≤ B

/-- 泛函。 -/
noncomputable def T (θ : S.α → S.ι → ℝ) (φ : 𝔽) : ℝ :=
  ∫ a, S.κ a * (S.Φ fun i => ((θ a i + S.e a i φ : ℝ) : ℂ)).re ∂S.m

/-- 点 `a` 处的复值数据，场为 `φ + z f`。 -/
noncomputable def vc (θ : S.α → S.ι → ℝ) (φ f : 𝔽) (z : ℂ) (a : S.α) : S.ι → ℂ :=
  (fun i => ((θ a i + S.e a i φ : ℝ) : ℂ)) + z • fun i => ((S.e a i f : ℝ) : ℂ)

/-- 复化。 -/
noncomputable def Tc (θ : S.α → S.ι → ℝ) (φ f : 𝔽) (z : ℂ) : ℂ := PI S.m S.κ S.Φ (S.vc θ φ f z)

variable {S} {θ θ' : S.α → S.ι → ℝ} {B : ℝ}

lemma e_meas (S : Shape F X) (φ : 𝔽) (i : S.ι) : Measurable fun a => S.e a i φ :=
  (S.em i).comp (measurable_const.prodMk measurable_id)

lemma vre_meas (S : Shape F X) {θ : S.α → S.ι → ℝ} (hθ : ∀ i, Measurable fun a => θ a i) (φ : 𝔽) :
    Measurable fun (a : S.α) (i : S.ι) => ((θ a i + S.e a i φ : ℝ) : ℂ) :=
  measurable_pi_iff.2 fun i => ((hθ i).add (S.e_meas φ i)).complex_ofReal

lemma ve_meas (S : Shape F X) (φ : 𝔽) :
    Measurable fun (a : S.α) (i : S.ι) => ((S.e a i φ : ℝ) : ℂ) :=
  measurable_pi_iff.2 fun i => (S.e_meas φ i).complex_ofReal

lemma ve_bd (S : Shape F X) (φ : 𝔽) :
    ∀ᵐ a ∂S.m, ‖fun i => ((S.e a i φ : ℝ) : ℂ)‖ ≤ S.cE * F.PX X φ := by
  filter_upwards [S.e_le] with a h
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg S.cE0 (F.PX_nonneg X φ))).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]; exact h i φ

lemma vre_bd (hθ : S.Adm θ B) (hB : 0 ≤ B) (φ : 𝔽) :
    ∀ᵐ a ∂S.m, ‖fun i => ((θ a i + S.e a i φ : ℝ) : ℂ)‖ ≤ B + S.cE * F.PX X φ := by
  filter_upwards [S.e_le, hθ.bd] with a h h'
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hB (mul_nonneg S.cE0 (F.PX_nonneg X φ)))).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (h' i) (h i φ))

/-- 实轴上的值。 -/
theorem Tc_real (θ : S.α → S.ι → ℝ) (φ f : 𝔽) (s : ℝ) : S.Tc θ φ f s = ((S.T θ (φ + s • f) : ℝ) : ℂ) := by
  have h1 : ∀ a, S.vc θ φ f s a = fun i => ((θ a i + S.e a i (φ + s • f) : ℝ) : ℂ) := fun a => by
    funext i
    simp only [vc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_smul]
    push_cast; ring
  have h2 : ∀ a, ((S.Φ fun i => ((θ a i + S.e a i (φ + s • f) : ℝ) : ℂ)).re : ℂ) =
      S.Φ fun i => ((θ a i + S.e a i (φ + s • f) : ℝ) : ℂ) := fun a => by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [← S.pol.conj]; simp only [Complex.conj_ofReal]
  have h3 : ((S.T θ (φ + s • f) : ℝ) : ℂ) = ∫ a, ((S.κ a * (S.Φ fun i =>
      ((θ a i + S.e a i (φ + s • f) : ℝ) : ℂ)).re : ℝ) : ℂ) ∂S.m := integral_ofReal.symm
  rw [Tc, PI, h3]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  show (S.κ a : ℂ) * S.Φ (S.vc θ φ f s a) = _
  beta_reduce
  rw [h1, Complex.ofReal_mul, h2 a]

/-- 沿复直线解析。 -/
theorem Tc_entire (hθ : S.Adm θ B) (hB : 0 ≤ B) (φ f : 𝔽) : Differentiable ℂ (S.Tc θ φ f) := by
  refine PI_entire S.pol S.κi S.κ0 (S.vre_meas hθ.meas φ).aestronglyMeasurable
    (S.ve_meas f).aestronglyMeasurable (B := B + S.cE * F.PX X φ + S.cE * F.PX X f) ?_ ?_
  · filter_upwards [vre_bd hθ hB φ] with a h
    have := mul_nonneg S.cE0 (F.PX_nonneg X f); linarith
  · filter_upwards [S.ve_bd f] with a h
    have := mul_nonneg S.cE0 (F.PX_nonneg X φ); linarith

lemma ln_T (θ : S.α → S.ι → ℝ) (φ f : 𝔽) : Fld.ln (S.T θ) φ f = fun s : ℝ => S.Tc θ φ f s :=
  funext fun s => (Tc_real θ φ f s).symm

/-- 泛函的正则性。 -/
theorem nice (hθ : S.Adm θ B) (hB : 0 ≤ B) (n : ℕ) : F.NiceN n X (S.T θ) where
  loc := fun φ ψ h => by
    refine integral_congr_ae ?_
    filter_upwards [S.e_le] with a ha
    have h1 : ∀ i, S.e a i φ = S.e a i ψ := fun i => by
      have h2 := ha i (φ - ψ)
      rw [sum_eq_zero fun x hx => h x hx, mul_zero, map_sub] at h2
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
    simp only [h1]
  meas := by
    have h1 : Measurable fun q : 𝔽 × S.α => S.κ q.2 *
        (S.Φ fun i => ((θ q.2 i + S.e q.2 i q.1 : ℝ) : ℂ)).re := by
      refine (S.κm.comp measurable_snd).mul (Complex.measurable_re.comp (S.pol.cont.measurable.comp ?_))
      exact measurable_pi_iff.2 fun i => (((hθ.meas i).comp measurable_snd).add (S.em i)).complex_ofReal
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := S.m)).measurable
  sm := fun φ f => by
    rw [ln_T]; exact contDiff_ofReal (Tc_entire hθ hB φ f) n

lemma PX_le_card {f : 𝔽} (hf : ∀ x ∈ X, F.p x f ≤ 1) : F.PX X f ≤ X.card := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- 多项式 `Φ` 的界中的常数与次数。 -/
noncomputable def cPol {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → ℂ} (h : IsPol Φ) : ℝ := (PI_bds.{0, 0} h).choose

noncomputable def dPol {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → ℂ} (h : IsPol Φ) : ℕ :=
  (PI_bds.{0, 0} h).choose_spec.choose

/-- 界中的常数，只依赖 `Φ`、`∫ κ`、`cE`、`|X|`。 -/
noncomputable def CB (S : Shape F X) : ℝ :=
  (∫ a, S.κ a ∂S.m) * cPol S.pol * (1 + S.cE + 2 * S.cE * X.card) ^ dPol S.pol * (1 + S.cE + 2 * S.cE * X.card)

/-- 次数。 -/
noncomputable def dB (S : Shape F X) : ℕ := dPol S.pol

lemma CB_nonneg (S : Shape F X) : 0 ≤ S.CB := by
  have h1 : 0 ≤ ∫ a, S.κ a ∂S.m := integral_nonneg S.κ0
  have h2 : 0 ≤ cPol S.pol := (PI_bds.{0, 0} S.pol).choose_spec.choose_spec.1
  have h3 := S.cE0
  unfold CB; positivity

/-- **多项式界与 Lipschitz 界**；常数只依赖形状。 -/
theorem Tc_bds (S : Shape F X) (θ θ' : S.α → S.ι → ℝ) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hθ : S.Adm θ B) (hθ' : S.Adm θ' B) (hθθ : ∀ᵐ a ∂S.m, ∀ i, |θ a i - θ' a i| ≤ δ) (φ φ' f : 𝔽)
    (hf : ∀ x ∈ X, F.p x f ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ‖S.Tc θ φ f z‖ ≤ S.CB * (1 + B + F.PX X φ) ^ S.dB ∧
      ‖S.Tc θ φ f z - S.Tc θ' φ' f z‖ ≤
        S.CB * (1 + B + F.PX X φ + F.PX X φ') ^ S.dB * (δ + F.PX X (φ - φ')) := by
  obtain ⟨hC, hb⟩ := (PI_bds.{0, 0} S.pol).choose_spec.choose_spec
  unfold CB dB
  change 0 ≤ cPol S.pol at hC
  set C := cPol S.pol with hCdef
  set d := dPol S.pol with hd
  replace hb : ∀ {α : Type} [MeasurableSpace α] (m : Measure α) (κ : α → ℝ), Integrable κ m → (∀ a, 0 ≤ κ a) →
      ∀ (v v' : α → S.ι → ℂ) (B δ : ℝ), AEStronglyMeasurable v m → AEStronglyMeasurable v' m → 0 ≤ B → 0 ≤ δ →
        (∀ᵐ a ∂m, ‖v a‖ ≤ B) → (∀ᵐ a ∂m, ‖v' a‖ ≤ B) → (∀ᵐ a ∂m, ‖v a - v' a‖ ≤ δ) →
        ‖PI m κ S.Φ v‖ ≤ (∫ a, κ a ∂m) * (C * (1 + B) ^ d) ∧
        ‖PI m κ S.Φ v - PI m κ S.Φ v'‖ ≤ (∫ a, κ a ∂m) * (C * (1 + B) ^ d * δ) := hb
  set K : ℝ := ∫ a, S.κ a ∂S.m with hK
  have hK0 : 0 ≤ K := integral_nonneg S.κ0
  set N : ℝ := 1 + S.cE + 2 * S.cE * X.card with hN
  have hN1 : 1 ≤ N := by have := S.cE0; rw [hN]; nlinarith [mul_nonneg S.cE0 (Nat.cast_nonneg (α := ℝ) X.card)]
  have hPf := PX_le_card hf
  have h0 := F.PX_nonneg X φ
  have h0' := F.PX_nonneg X φ'
  have h0f := F.PX_nonneg X f
  have h0d := F.PX_nonneg X (φ - φ')
  have hcE := S.cE0
  have hmeas : ∀ {θ : S.α → S.ι → ℝ} (φ : 𝔽), S.Adm θ B → AEStronglyMeasurable (S.vc θ φ f z) S.m :=
    fun φ h => ((S.vre_meas h.meas φ).add ((S.ve_meas f).const_smul z)).aestronglyMeasurable
  have hvb : ∀ {θ : S.α → S.ι → ℝ} (φ : 𝔽), S.Adm θ B →
      ∀ᵐ a ∂S.m, ‖S.vc θ φ f z a‖ ≤ B + S.cE * F.PX X φ + 2 * S.cE * X.card := by
    intro θ φ h
    filter_upwards [vre_bd h hB φ, S.ve_bd f] with a h1 h2
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul]
    calc ‖z‖ * _ ≤ 2 * (S.cE * X.card) := mul_le_mul hz (h2.trans (mul_le_mul_of_nonneg_left hPf hcE))
          (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hbase : ∀ {P : ℝ}, 0 ≤ P → 1 + (B + S.cE * P + 2 * S.cE * X.card) ≤ N * (1 + B + P) := by
    intro P hP
    have e1 : 0 ≤ S.cE * X.card := mul_nonneg hcE (Nat.cast_nonneg _)
    have e2 : 0 ≤ S.cE * B := mul_nonneg hcE hB
    have e3 : 0 ≤ S.cE * X.card * B := mul_nonneg e1 hB
    have e4 : 0 ≤ S.cE * X.card * P := mul_nonneg e1 hP
    rw [hN]; nlinarith
  constructor
  · have h1 := (hb S.m S.κ S.κi S.κ0 (S.vc θ φ f z) (S.vc θ φ f z) (B + S.cE * F.PX X φ + 2 * S.cE * X.card) 0
      (hmeas φ hθ) (hmeas φ hθ) (by positivity) le_rfl (hvb φ hθ) (hvb φ hθ)
      (Eventually.of_forall fun a => by simp)).1
    refine h1.trans ?_
    have h2 : (1 + (B + S.cE * F.PX X φ + 2 * S.cE * X.card)) ^ d ≤ N ^ d * (1 + B + F.PX X φ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hbase h0) d
    calc K * (C * (1 + (B + S.cE * F.PX X φ + 2 * S.cE * X.card)) ^ d)
        ≤ K * (C * (N ^ d * (1 + B + F.PX X φ) ^ d)) := by gcongr
      _ = K * C * N ^ d * (1 + B + F.PX X φ) ^ d := by ring
      _ ≤ K * C * N ^ d * N * (1 + B + F.PX X φ) ^ d :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hN1) (by positivity)
  · set P := F.PX X φ + F.PX X φ' with hP
    have hvb' : ∀ {θ : S.α → S.ι → ℝ} (ψ : 𝔽), S.Adm θ B → F.PX X ψ ≤ P →
        ∀ᵐ a ∂S.m, ‖S.vc θ ψ f z a‖ ≤ B + S.cE * P + 2 * S.cE * X.card := by
      intro θ ψ h hψ
      filter_upwards [hvb ψ h] with a h1
      have := mul_le_mul_of_nonneg_left hψ hcE
      linarith
    have hd : ∀ᵐ a ∂S.m, ‖S.vc θ φ f z a - S.vc θ' φ' f z a‖ ≤ N * (δ + F.PX X (φ - φ')) := by
      filter_upwards [hθθ, S.e_le] with a h1 h2
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have h3 : (S.vc θ φ f z a - S.vc θ' φ' f z a) i =
          ((θ a i - θ' a i + S.e a i (φ - φ') : ℝ) : ℂ) := by
        simp only [vc, Pi.sub_apply, Pi.add_apply, map_sub]
        push_cast; ring
      rw [h3, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ((add_le_add (h1 i) (h2 i _)).trans ?_)
      have e1 : 0 ≤ S.cE * X.card := mul_nonneg hcE (Nat.cast_nonneg _)
      have e2 := mul_nonneg hcE hδ
      have e3 := mul_nonneg e1 hδ
      have e4 := mul_nonneg e1 h0d
      show δ + S.cE * F.PX X (φ - φ') ≤ _
      rw [hN]; nlinarith
    have h1 := (hb S.m S.κ S.κi S.κ0 (S.vc θ φ f z) (S.vc θ' φ' f z) (B + S.cE * P + 2 * S.cE * X.card)
      (N * (δ + F.PX X (φ - φ')))
      (hmeas φ hθ) (hmeas φ' hθ') (by positivity) (by positivity) (hvb' φ hθ (by linarith))
      (hvb' φ' hθ' (by linarith)) hd).2
    refine h1.trans ?_
    have h2 : (1 + (B + S.cE * P + 2 * S.cE * X.card)) ^ d ≤ N ^ d * (1 + B + P) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hbase (by positivity)) d
    calc K * (C * (1 + (B + S.cE * P + 2 * S.cE * X.card)) ^ d * (N * (δ + F.PX X (φ - φ'))))
        ≤ K * (C * (N ^ d * (1 + B + P) ^ d) * (N * (δ + F.PX X (φ - φ')))) := by gcongr
      _ = _ := by rw [hP, ← add_assoc]; ring

end Shape

end Flow

end ConformalPhi4
