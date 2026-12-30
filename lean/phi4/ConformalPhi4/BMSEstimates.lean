import ConformalPhi4.BMSConcreteStep
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! 附录 B 的分析接口。参数与协方差数据为估计的输入。 -/

open Set Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling Classical

/-- 用欧氏长度表示 A0 的支集与核权重。 -/
noncomputable def euclideanLength (x : E3) : ℝ := ‖(WithLp.toLp 2 x : R3)‖

/-- 在规范坐标中反射一个坐标。 -/
noncomputable def reflectE (i : Fin 3) (x : E3) : E3 :=
  WithLp.ofLp (reflectCoord i (WithLp.toLp 2 x))

/-- A0 的 C1–C5。C 与 C⁺ 取光滑的协方差，估计只用其二阶局部界。 -/
structure CovarianceData (K₁ : ℝ) (σ L : ℕ) (ε : ℝ) where
  Γ : Sm
  C : Sm
  Cp : Sm
  positive : ∀ (S : Finset E3) (r : E3 → ℝ),
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, r x * r y * (Γ : E3 → ℝ) (x - y)
  reflection : ∀ i x, (Γ : E3 → ℝ) (reflectE i x) = (Γ : E3 → ℝ) x
  support : ∀ x, (L : ℝ) ≤ euclideanLength x → (Γ : E3 → ℝ) x = 0
  derivativeL1 : ∑ a ∈ (mi σ).filter (· ≠ 0), ∑ b ∈ (mi σ).filter (· ≠ 0),
    (∫ x : E3, |(pa (a + b) Γ : E3 → ℝ) x|) ≤ K₁
  derivativeOrigin : ∑ a ∈ (mi σ).filter (· ≠ 0), |(pa (a + a) Γ : E3 → ℝ) 0| ≤ K₁
  gammaL1 : (∫ x : E3, |(Γ : E3 → ℝ) x|) ≤ K₁ * (L : ℝ) ^ ((3 + ε) / 2)
  gammaOrigin : (Γ : E3 → ℝ) 0 ≤ K₁
  covariance_split : ∀ x,
    (C : E3 → ℝ) x = (Γ : E3 → ℝ) x +
      (L : ℝ) ^ (-(3 - ε) / 2) * (Cp : E3 → ℝ) ((L : ℝ)⁻¹ • x)
  reflection_C : ∀ i x, (C : E3 → ℝ) (reflectE i x) = (C : E3 → ℝ) x
  reflection_Cp : ∀ i x, (Cp : E3 → ℝ) (reflectE i x) = (Cp : E3 → ℝ) x
  shortDistance : ∀ a ∈ mi 2, ∀ x, euclideanLength x ≤ 1 →
    |(pa a C : E3 → ℝ) x| ≤ K₁ ∧ |(pa a Cp : E3 → ℝ) x| ≤ K₁
  scaledGamma : ∀ x, x ≠ 0 → euclideanLength x < 1 →
    |(L : ℝ) ^ ((3 - ε) / 2) * (Γ : E3 → ℝ) ((L : ℝ) • x)| ≤
      K₁ * euclideanLength x ^ (-(3 - ε) / 2)

abbrev CovarianceData.cov {K₁ : ℝ} {σ L : ℕ} {ε : ℝ} (D : CovarianceData K₁ σ L ε) : Cov :=
  ⟨D.C, D.Cp⟩

/-- B0 的中心高斯测度在正则场上的实现。 -/
structure FluctuationLaw {K₁ : ℝ} {σ L : ℕ} {ε : ℝ} (D : CovarianceData K₁ σ L ε) where
  P : Measure Sm
  probability : IsProbabilityMeasure P
  gaussian : IsGaussianProcess (fun (x : E3) (φ : Sm) => (φ : E3 → ℝ) x) P
  centered : ∀ x, ∫ φ, (φ : E3 → ℝ) x ∂P = 0
  covariance : ∀ x y, ∫ φ, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂P = (D.Γ : E3 → ℝ) (x - y)

/-- B0 的依赖于 L、ε、ḡ 的四个标度量。 -/
noncomputable def scalingDimension (ε : ℝ) : ℝ := (3 - ε) / 4
noncomputable def activityRadius (c gbar : ℝ) : ℝ := c * gbar ^ (-(1 / 4) : ℝ)
noncomputable def referenceRadius (L : ℕ) (ε : ℝ) : ℝ := (L : ℝ) ^ ((3 + ε) / 4)
noncomputable def fluctuationStrength (L : ℕ) (ε κ' : ℝ) : ℝ := κ' * (L : ℝ) ^ (-(3 + ε) / 2)

/-- 任意块集的物理区域，由半开块分割。 -/
def blockRegion (X : Finset Blk) : Set E3 := ⋃ x ∈ X, cb x

/-- B3 中 |Y| 的含义。 -/
noncomputable def positiveBlocks (X : Finset Blk) (Y : Set E3) : ℕ := by
  classical
  exact (X.filter fun x => 0 < (volume : Measure E3) (Y ∩ cb x)).card

variable {σ : ℕ} {hσ : 2 ≤ σ}

/-- 取 Y 内的导数调节子。 -/
noncomputable def regulatorOn {X : Finset Blk} (κ : ℝ) (Y : Set E3) (φ : Field σ hσ X) : ℝ :=
  Real.exp (κ * ∑ x : X, ∑ a : {a // a ∈ mi σ}, if a.val = 0 then 0 else
    ∫ y in Y ∩ cb x.val, ((φ.val.ofLp x).ofLp a y) ^ 2)

/-- 余体积上的四次积分。 -/
noncomputable def quarticOn {X : Finset Blk} (Y : Set E3) (φ : Field σ hσ X) : ℝ :=
  ∑ x : X, ∫ y in Y ∩ cb x.val, (fieldTrace φ x (zeroIndex 2) y) ^ 4

/-- B3 与 B12 中共同的复耦合范围。 -/
def InCouplingRange (A gbar δ : ℝ) (g m : ℂ) : Prop :=
  ‖g - (gbar : ℂ)‖ ≤ gbar / 2 ∧ ‖m‖ ≤ A * gbar ^ (2 - δ)

/-- B5 中核的定义与等价类代表相符。 -/
def CovarianceKernels (L : ℕ) (ε : ℝ) (C : Cov) (v : WeightedKernels) : Prop :=
  ∀ p : Fin 3, v.rep p =ᵐ[volume]
    fun x : R3 => (covariancePower L (scalingDimension ε) C (p.val + 1) (WithLp.ofLp x) : ℂ)

/-- B0 的两种聚合物范数。 -/
noncomputable def globalFieldNorm (L j : ℕ) (p h κ : ℝ)
    (K : ∀ X : Finset Blk, Field σ hσ X → ℂ) : ℝ≥0∞ :=
  polymerNorm L j p (fun X => fieldNorm h κ (K X))

noncomputable def globalZeroNorm (L j : ℕ) (p h : ℝ)
    (K : ∀ X : Finset Blk, Field σ hσ X → ℂ) : ℝ≥0∞ :=
  polymerNorm L j p (fun X => zeroFieldNorm h (K X))

/-- B3 的某一势的两种逐场界。 -/
def StablePotential {X : Finset Blk} (h hstar gbar : ℝ) (Y : Set E3)
    (V : Field σ hσ X → ℂ) : Prop :=
  ∀ φ,
    fieldJet h (fun ψ => Complex.exp (-V ψ)) φ ≤
      ENNReal.ofReal (2 ^ positiveBlocks X Y * Real.exp (-(gbar / 4) * quarticOn Y φ)) ∧
    fieldJet hstar (fun ψ => Complex.exp (-V ψ)) φ ≤ (2 : ℝ≥0∞) ^ positiveBlocks X Y

/-- B1–B6 的局部分析估计。外层接口按 B0 的次序选其参数。 -/
structure LocalEstimates (K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK : ℝ) (σ L : ℕ) (hσ : 2 ≤ σ)
    (ε gbar p : ℝ) (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D) : Prop where
  /-- B1 的三条积分界。常数 2 与 L、ε、ḡ 无关。 -/
  regulator : ∀ (X : Finset Blk) (i : ℕ), (∀ x ∈ X, x.lev = i) → ∀ φ : Field σ hσ X,
    let α := fluctuationStrength L ε κ'
    Integrable (fun ζ => largeReg κ (restrictSmooth σ hσ X ζ + φ)) M.P ∧
    Integrable (fun ζ => fluctReg κ α (restrictSmooth σ hσ X ζ)) M.P ∧
    Integrable (fun ζ => jointReg κ α (restrictSmooth σ hσ X ζ) φ) M.P ∧
    (∫ ζ, largeReg κ (restrictSmooth σ hσ X ζ + φ) ∂M.P) ≤
      2 ^ X.card * largeReg (2 * κ) φ ∧
    (∫ ζ, fluctReg κ α (restrictSmooth σ hσ X ζ) ∂M.P) ≤ 2 ^ X.card ∧
    (∫ ζ, jointReg κ α (restrictSmooth σ hσ X ζ) φ ∂M.P) ≤
      2 ^ X.card * largeReg (3 * κ) φ
  /-- B2(i)。K₀ 只依赖 B0 中 L 以前的常数。 -/
  pointwiseFluctuation : ∀ (X : Finset Blk) (i : ℕ), (∀ x ∈ X, x.lev = i) →
    ∀ (ζ : Field σ hσ X) (j : ℕ), j ≤ 9 →
    directionNorm σ hσ X ζ ^ j ≤
      K₀ * (fluctuationStrength L ε κ') ^ (-(j : ℝ) / 2) *
        fluctReg κ (fluctuationStrength L ε κ') ζ
  /-- B2(ii)。K₀(γ) 由 γ 和 B0 中 L 以前的常数决定。 -/
  pointwiseField : ∀ (Z : Finset Blk) (i : ℕ), IsPoly L i Z → Z.card ≤ 8 →
    ∀ (Y : Set E3), MeasurableSet Y → Y ⊆ blockRegion Z →
      (1 / 2 : ℝ≥0∞) ≤ volume (blockRegion Z \ Y) →
    ∀ (φ : Field σ hσ Z) (j : ℕ), j ≤ 9 →
      directionNorm σ hσ Z φ ^ j ≤ γK * gbar ^ (-(j : ℝ) / 4) *
        Real.exp (γ * gbar * quarticOn (blockRegion Z \ Y) φ) * largeReg κ φ
  /-- B3。两种导数半径下的三种 Wick 势。 -/
  stability : ∀ (X : Finset Blk) (i : ℕ), (∀ x ∈ X, x.lev = i) →
    ∀ Y : Set E3, MeasurableSet Y → Y ⊆ blockRegion X →
    ∀ g m, InCouplingRange A gbar (1 / 6) g m →
      let h := activityRadius c gbar
      let hstar := referenceRadius L ε
      let ct := (L : ℝ) ^ (-(3 - ε) / 2) * (D.Cp : E3 → ℝ) 0
      StablePotential (hσ := hσ) (X := X) h hstar gbar Y (potential Y g m ((D.C : E3 → ℝ) 0)) ∧
      StablePotential (hσ := hσ) (X := X) h hstar gbar Y (potential Y g m ct) ∧
      StablePotential (hσ := hσ) (X := X) h hstar gbar Y (potential Y
        (((L : ℝ) ^ ε : ℝ) * g) (((L : ℝ) ^ ((3 + ε) / 2) : ℝ) * m) ((D.Cp : E3 → ℝ) 0))
  /-- B4。Cₗ 可依赖 L 和前序参数。 -/
  pBound : ∀ (l : Blk) (g m : ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 6 →
    InCouplingRange A gbar δ g m →
    let f := localP (σ := σ) (hσ := hσ) (l := l) g m ((D.C : E3 → ℝ) 0)
      ((L : ℝ) ^ (-(3 - ε) / 2) * (D.Cp : E3 → ℝ) 0)
    jointNorm (activityRadius c gbar) κ (fluctuationStrength L ε κ') f ≤
      ENNReal.ofReal (Cₗ * gbar ^ (1 / 4 : ℝ)) ∧
    fluctNorm (referenceRadius L ε) κ (fluctuationStrength L ε κ') f ≤
      ENNReal.ofReal (Cₗ * gbar)
  /-- B5(i)。Cₗ 还可依赖 p。 -/
  qBound : ∀ (i : ℕ) (g m : ℂ) (w : WeightedKernels), InCouplingRange A gbar (1 / 6) g m →
    w.kernelNorm ≤ A →
    let K := fun X (φ : Field σ hσ X) => localQ L i g D.C w φ *
      Complex.exp (-potential Set.univ g m ((D.C : E3 → ℝ) 0) φ)
    globalFieldNorm L i p (activityRadius c gbar) κ K ≤ ENNReal.ofReal (Cₗ * gbar ^ (1 / 2 : ℝ)) ∧
    globalZeroNorm L i p (referenceRadius L ε) K ≤ ENNReal.ofReal (Cₗ * gbar ^ 2)
  /-- B5(ii)。Kᵥ 只依赖 K₁。 -/
  vBound : ∃ v : WeightedKernels, CovarianceKernels L ε D.cov v ∧ v.kernelNorm ≤ Kᵥ
  /-- B6(i)。K₀ 与 L、ε、ḡ 无关。 -/
  taylorFluctuation : ∀ (i : ℕ) (X : Finset Blk), IsPoly L i X →
    ∀ K : Activity σ hσ X,
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let n := zeroFieldNorm hstar K + ENNReal.ofReal ((hstar / h) ^ 9) * fieldNorm h κ K
    n ≠ ⊤ →
      (∀ φ, Integrable (fun ζ => K (restrictSmooth σ hσ X ζ + φ)) M.P) ∧
      ContDiff ℝ 9 (fun φ => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂M.P) ∧
      (∀ ζ, fieldJet hstar K ζ ≤
        ENNReal.ofReal (K₀ * fluctReg κ (fluctuationStrength L ε κ') ζ) * n) ∧
      zeroFieldNorm hstar (fun φ => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂M.P) ≤
        ENNReal.ofReal (K₀ * 2 ^ X.card) * n
  /-- B6(ii)，即 (5.60)。K₀(γ) 的依赖同 B2(ii)。 -/
  taylorField : ∀ (Z : Finset Blk) (i : ℕ), IsPoly L i Z → Z.card ≤ 8 →
    ∀ Y : Set E3, MeasurableSet Y → Y ⊆ blockRegion Z →
      (1 / 2 : ℝ≥0∞) ≤ volume (blockRegion Z \ Y) →
    ∀ (K : Activity σ hσ Z) (h' : ℝ), activityRadius c gbar ≤ h' →
    ∀ φ,
      let h := activityRadius c gbar
      let n := zeroFieldNorm h K + ENNReal.ofReal ((h / h') ^ 9) *
        ⨆ ψ, fieldJet h' K ψ / ENNReal.ofReal (regulatorOn κ Y ψ)
      n ≠ ⊤ →
      fieldJet h K φ ≤ ENNReal.ofReal
        (γK * Real.exp (γ * gbar * quarticOn (blockRegion Z \ Y) φ) * largeReg κ φ) * n

/-- B9 允许随涨落与外场分别变化的活动度。 -/
abbrev DoubleActivity (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) :=
  Field σ hσ X → Activity σ hσ X

/-- B9 的一般涨落步。候选组的几何与 B12 使用同一个有限和。 -/
noncomputable def fluctuationFor (L : ℕ) (hL : Odd L) (ε : ℝ) (D : Cov)
    (P : Measure Sm) (g m : ℂ) (K : ∀ X, DoubleActivity σ hσ X)
    (p : ∀ l : Blk, DoubleActivity σ hσ {l}) (Z : Finset Blk) (φ : Field σ hσ Z) : ℂ := by
  classical
  let d := scalingDimension ε
  let ct := (L : ℝ) ^ (-(2 * d)) * D.Cp 0
  let fineMem := fun (x : Blk) => up (L := L) x ∈ Z
  let pullBlock := fun (x : Blk) (hx : fineMem x) =>
    shrinkField hL d (X := {x}) (fun _ hy => (mem_singleton.1 hy).symm ▸ hx) φ
  exact if IsPoly L 1 Z then fluctStep L P (kids L (nb Z))
    (fun x => if hx : fineMem x then
      Complex.exp (-potential Set.univ g m ct (pullBlock x hx)) else 1)
    (fun X ζ => if hX : ∀ x ∈ X, fineMem x then
      K X (restrictSmooth σ hσ X ζ) (shrinkField hL d hX φ) else 0)
    (fun l ζ => if hl : fineMem l then p l (restrictSmooth σ hσ {l} ζ) (pullBlock l hl)
      else 0) Z else 0

theorem fluctuationFor_supported (L : ℕ) (hL : Odd L) (ε : ℝ) (D : Cov)
    (M : Measure Sm) (g m : ℂ) (K : ∀ X, DoubleActivity σ hσ X)
    (P : ∀ l : Blk, DoubleActivity σ hσ {l}) :
    SupportedOnPolymers L 1 (fluctuationFor L hL ε D M g m K P) := by
  intro Z hZ φ
  simp [fluctuationFor, hZ]

/-- 分块后的 Wick 势。 -/
noncomputable def coarsePotential {l : Blk} (L : ℕ) (ε : ℝ) (D : Cov) (g m : ℂ)
    (φ : Field σ hσ {l}) : ℂ :=
  potential Set.univ (((L : ℝ) ^ ε : ℝ) * g)
    (((L : ℝ) ^ ((3 + ε) / 2) : ℝ) * m) (D.Cp 0) φ

/-- B11 的一般抽取。只评价目标聚合物中各块与子聚合物上的场。 -/
noncomputable def extractionFor (L : ℕ) (ε : ℝ) (D : Cov) (g m : ℂ)
    (K : ∀ X, Activity σ hσ X) (F₀ : Finset Blk → Blk → ℂ)
    (F₁ : ∀ (_W : Finset Blk) (l : Blk), Field σ hσ {l} → ℂ) (Z : Finset Blk)
    (φ : Field σ hσ Z) : ℂ := by
  classical
  exact if IsPoly L 1 Z then extractStep L (nb Z)
    (fun l => if hl : l ∈ Z then Complex.exp (-coarsePotential L ε D g m
      (restrictField (singleton_subset_iff.2 hl) φ)) else 1)
    (fun X => if hX : X ⊆ Z then K X (restrictField hX φ) else 0)
    (fun W l => if hl : l ∈ Z then F₀ W l + F₁ W l (restrictField (singleton_subset_iff.2 hl) φ)
      else 0)
    (fun l => ∑ W ∈ sm L l, F₀ W l) Z else 0

theorem extractionFor_supported (L : ℕ) (ε : ℝ) (D : Cov) (g m : ℂ)
    (K : ∀ X, Activity σ hσ X) (F₀ : Finset Blk → Blk → ℂ)
    (F₁ : ∀ (_W : Finset Blk) (l : Blk), Field σ hσ {l} → ℂ) :
    SupportedOnPolymers L 1 (extractionFor L ε D g m K F₀ F₁) := by
  intro Z hZ φ
  simp [extractionFor, hZ]

/-- 抽取中的稳定性条件，保留 B11 的复圆盘余量。 -/
def ExtractionStable (L : ℕ) (ε radius : ℝ) (D : Cov) (g m : ℂ)
    (F₀ : Finset Blk → Blk → ℂ)
    (F₁ : ∀ (_W : Finset Blk) (l : Blk), Field σ hσ {l} → ℂ)
    (N : ∀ l : Blk, (Field σ hσ {l} → ℂ) → ℝ≥0∞) : Prop :=
  ∀ l : Blk, l.lev = 1 →
    ‖∑ W ∈ sm L l, F₀ W l‖ ≤ Real.log 2 ∧
    ∀ z : Finset Blk → ℂ, (∀ W ∈ sm L l, ‖z W‖ ≤ 2 * radius) →
    N l (fun φ => Complex.exp (-coarsePotential L ε D g m φ -
      ∑ W ∈ sm L l, z W * (F₀ W l + F₁ W l φ))) ≤ 4

/-- 块位置的格点平移。 -/
def translateBlock (y : Fin 3 → ℤ) (x : Blk) : Blk := ⟨x.lev, x.pos + y⟩

/-- 坐标反射作用于块位置。 -/
def reflectBlock (i : Fin 3) (x : Blk) : Blk := ⟨x.lev, fun j => if j = i then -x.pos j else x.pos j⟩

/-- 两组场数据逐块按给定的坐标轴作用对应。 -/
def RelatedFields {X Y : Finset Blk} (b : Blk → Blk) (T : E3 → E3)
    (s : MultiIndex → ℝ) (φ : Field σ hσ X) (ψ : Field σ hσ Y) : Prop :=
  ∀ (x : X) (hx : b x.val ∈ Y) (a : {a // a ∈ mi σ}),
    ((ψ.val.ofLp ⟨b x.val, hx⟩).ofLp a : E3 → ℝ) =ᵐ[volume.restrict (cb (b x.val))]
      fun z => s a.val * (φ.val.ofLp x).ofLp a (T z)

/-- B0 余项的偶性、平移不变性和反射不变性。 -/
structure RemainderSymmetry (L j : ℕ)
    (R : ∀ X : Finset Blk, Field σ hσ X → ℂ) : Prop where
  even : ∀ X, IsPoly L j X → ∀ φ, R X (-φ) = R X φ
  translation : ∀ (X : Finset Blk), IsPoly L j X → ∀ (a : Fin 3 → ℤ)
    (φ : Field σ hσ X) (ψ : Field σ hσ (X.image (translateBlock a))),
    RelatedFields (translateBlock a) (fun z => z - fun k => (a k : ℝ)) (fun _ => 1) φ ψ →
      R (X.image (translateBlock a)) ψ = R X φ
  reflection : ∀ (X : Finset Blk), IsPoly L j X → ∀ (i : Fin 3)
    (φ : Field σ hσ X) (ψ : Field σ hσ (X.image (reflectBlock i))),
    RelatedFields (reflectBlock i) (reflectE i) (fun a => (-1 : ℝ) ^ a i) φ ψ →
      R (X.image (reflectBlock i)) ψ = R X φ

/-- B12 复直线的参数化。 -/
noncomputable def affineInput (u v : StepInput σ hσ) (z : ℂ) : StepInput σ hσ where
  g := u.g + z * v.g
  m := u.m + z * v.m
  w := u.w + z • v.w
  R := fun X φ => u.R X φ + z * v.R X φ

/-- B12 中的同一组输入盒条件。 -/
structure InStepRange (L : ℕ) (A Rmax κ c ε gbar δ η : ℝ) (u : StepInput σ hσ) : Prop where
  couplings : InCouplingRange A gbar δ u.g u.m
  kernels : u.w.kernelNorm ≤ A
  symmetry : RemainderSymmetry L 0 u.R
  support : SupportedOnPolymers L 0 u.R
  regular : ∀ X, IsPoly L 0 X → ∃ K : Activity σ hσ X, K.toFun = u.R X
  activity : globalFieldNorm L 0 0 (activityRadius c gbar) κ u.R ≤
    ENNReal.ofReal (Rmax * gbar ^ (3 / 4 - η))
  zeroActivity : globalZeroNorm L 0 0 (referenceRadius L ε) u.R ≤
    ENNReal.ofReal (Rmax * gbar ^ (11 / 4 - η))

/-- B12 的取实值条件。 -/
def RealInput (L j : ℕ) (u : StepInput σ hσ) : Prop :=
  u.g.im = 0 ∧ u.m.im = 0 ∧ (∀ p, ∀ᵐ x : R3, (u.w.rep p x).im = 0) ∧
    ∀ X, IsPoly L j X → ∀ φ, (u.R X φ).im = 0

/-- B12 用的 R 抽取系数。 -/
noncomputable def stepRCoef (L : ℕ) (ε : ℝ) (D : Cov) (M : Measure Sm)
    (u : StepInput σ hσ) (X : Finset Blk) : Fin 6 → ℂ :=
  extractR M (fun ζ => restrictSmooth σ hσ X ζ) (u.R X) u.g u.m
    ((L : ℝ) ^ (-(3 - ε) / 2) * D.Cp 0)

/-- B12 用的真空抽取项。 -/
noncomputable def stepF₀ (L : ℕ) (ε : ℝ) (D : Cov) (M : Measure Sm) (u : StepInput σ hσ) :
    Finset Blk → Blk → ℂ :=
  fun W l => extractF₀ L (scalingDimension ε) D (((L : ℝ) ^ ε : ℝ) * u.g) W l
    (stepRCoef L ε D M u)

/-- B12 用的场依赖抽取项。 -/
noncomputable def stepF₁ (L : ℕ) (ε : ℝ) (D : Cov) (M : Measure Sm) (u : StepInput σ hσ)
    (W : Finset Blk) (l : Blk) (φ : Field σ hσ {l}) : ℂ :=
  extractF₁ L (scalingDimension ε) D (((L : ℝ) ^ ε : ℝ) * u.g) W (stepRCoef L ε D M u) φ

/-- B9、B11、B12 的分析估计。在最外层按 B0 依赖次序提供常数。 -/
structure StepEstimates (K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius : ℝ)
    (σ L : ℕ) (hσ : 2 ≤ σ) (hL : Odd L) (ε gbar p η : ℝ)
    (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D) : Prop where
  /-- B9。零场界另外要求每个双场活动度有有限的全场范数，以便在零场附近对积分求导。 -/
  fluctuationBound : ∀ g m, InCouplingRange A gbar (1 / 6) g m →
    ∀ (K : ∀ X, DoubleActivity σ hσ X) (P : ∀ l : Blk, DoubleActivity σ hσ {l}),
    (∀ X, ¬ IsPoly L 0 X → ∀ ζ φ, K X ζ φ = 0) →
    (∀ X, IsPoly L 0 X → ∀ φ : Field σ hσ X,
      Measurable (fun ζ : Sm => K X (restrictSmooth σ hσ X ζ) φ)) →
    (∀ l : Blk, l.lev = 0 → ∀ φ : Field σ hσ {l},
      Measurable (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ)) →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let α := fluctuationStrength L ε κ'
    let s := polymerNorm L 0 0 (fun X => jointNorm h κ α fun ζ φ => K X ζ φ) +
      ⨆ l : {l : Blk // l.lev = 0}, jointNorm h κ α fun ζ φ => P l.val ζ φ
    let sstar := polymerNorm L 0 0 (fun X => fluctNorm hstar κ α fun ζ φ => K X ζ φ) +
      ⨆ l : {l : Blk // l.lev = 0}, fluctNorm hstar κ α fun ζ φ => P l.val ζ φ
    let S := fluctuationFor L hL ε D.cov M.P g m K P
    (s ≤ ENNReal.ofReal cₗ →
      globalFieldNorm L 1 p h κ S ≤ ENNReal.ofReal Cₗ * s) ∧
    ((∀ X, IsPoly L 0 X → jointNorm h κ α (fun ζ φ => K X ζ φ) ≠ ⊤) →
      (∀ l : Blk, l.lev = 0 → jointNorm h κ α (fun ζ φ => P l ζ φ) ≠ ⊤) →
      sstar ≤ ENNReal.ofReal cₗ →
      globalZeroNorm L 1 p hstar S ≤ ENNReal.ofReal Cₗ * sstar)
  /-- B11。抽取半径下界、输入小量常数由 L、p 和前序参数决定。 -/
  extractionBound : ∀ g m, InCouplingRange A gbar (1 / 6) g m →
    ∀ (K : ∀ X, Activity σ hσ X) (F₀ : Finset Blk → Blk → ℂ)
      (F₁ : ∀ (_W : Finset Blk) (l : Blk), Activity σ hσ {l}) (R : ℝ),
      SupportedOnPolymers L 1 (fun X => K X) →
      extractRadius ≤ R →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let f := fun W l φ => (F₁ W l) φ
    let E := extractionFor L ε D.cov g m K F₀ f
    let t := globalFieldNorm L 1 (p + 4) h κ (fun X => K X)
    let tstar := globalZeroNorm L 1 (p + 4) hstar (fun X => K X)
    (ExtractionStable L ε R D.cov g m F₀ f (fun _ => fieldNorm h κ) →
      t ≤ ENNReal.ofReal extractSmall →
      globalFieldNorm L 1 p h κ E ≤ ENNReal.ofReal K₀ * (t + ENNReal.ofReal (Cₗ / R))) ∧
    (ExtractionStable L ε R D.cov g m F₀ f (fun _ => zeroFieldNorm hstar) →
      tstar ≤ ENNReal.ofReal extractSmall →
      globalZeroNorm L 1 p hstar E ≤ ENNReal.ofReal K₀ * (tstar + ENNReal.ofReal (Cₗ / R)))
  /-- B11 末句。对实际 B12 抽取函数的两种半径分别验证稳定性。 -/
  extractionStability : ∀ (δ : ℝ) (u : StepInput σ hσ), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange L A A κ c ε gbar δ η u →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let R := cₗ * gbar⁻¹
    let Rstar := cₗ * (gbar ^ 2)⁻¹
    extractRadius ≤ R ∧ extractRadius ≤ Rstar ∧
    ExtractionStable L ε R D.cov u.g u.m (stepF₀ L ε D.cov M.P u)
      (stepF₁ L ε D.cov M.P u) (fun _ => fieldNorm h κ) ∧
    ExtractionStable L ε Rstar D.cov u.g u.m (stepF₀ L ε D.cov M.P u)
      (stepF₁ L ε D.cov M.P u) (fun _ => zeroFieldNorm hstar)
  /-- B12 的 α₄、α₂、a、b 和真空能界。K₀ 在 L 以前固定，Cₗ 在 L 以后固定。 -/
  stepCoefficients : ∀ (δ : ℝ) (u : StepInput σ hσ), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange L A A κ c ε gbar δ η u →
    let aR := stepRCoef L ε D.cov M.P u
    let α₄ : ℂ := ((L : ℝ) ^ ε : ℝ) * ∑ X ∈ sm L FSp.Δ₀, aR X 0
    let α₂ : ℂ := ((L : ℝ) ^ ((3 + ε) / 2) : ℝ) * ∑ X ∈ sm L FSp.Δ₀, aR X 1
    let av := 36 * ∫ y, covariancePower L (scalingDimension ε) D.cov 2 y
    let bv := 48 * ∫ y, covariancePower L (scalingDimension ε) D.cov 3 y
    ‖α₄‖ + ‖α₂‖ ≤ K₀ * (L : ℝ) ^ (-5 : ℝ) * gbar ^ (11 / 4 - η) ∧
      |av| ≤ K₀ * Real.log L ∧ |bv| ≤ K₀ * (L : ℝ) ^ (3 / 2 : ℝ) ∧
      ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm L l, stepF₀ L ε D.cov M.P u W l‖ ≤ Cₗ * gbar ^ 2
  /-- B12 的两个 R' 界。Cₗ 与 ε、ḡ 无关。 -/
  stepRemainders : ∀ (δ : ℝ) (u : StepInput σ hσ) (v : WeightedKernels), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange L A A κ c ε gbar δ η u → CovarianceKernels L ε D.cov v →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let n := globalFieldNorm L 0 0 h κ u.R
    let nstar := globalZeroNorm L 0 0 hstar u.R
    let u' := concreteStep L hL (scalingDimension ε) D.cov M.P id v u
    globalFieldNorm L 1 0 h κ u'.R ≤
      ENNReal.ofReal (K₀ * (L : ℝ) ^ (-(1 - ε) / 2)) * n + ENNReal.ofReal (Cₗ * gbar ^ (3 / 4 : ℝ)) ∧
    globalZeroNorm L 1 0 hstar u'.R ≤
      ENNReal.ofReal (K₀ * (L : ℝ) ^ (-(1 - ε) / 2)) *
        (nstar + ENNReal.ofReal (Cₗ * gbar ^ (9 / 4 : ℝ)) * n) + ENNReal.ofReal (Cₗ * gbar ^ (11 / 4 : ℝ))
  /-- B12 的活动度类、对称性及实值保持。 -/
  stepRegularity : ∀ (δ : ℝ) (u : StepInput σ hσ) (v : WeightedKernels), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange L A A κ c ε gbar δ η u → CovarianceKernels L ε D.cov v →
    let u' := concreteStep L hL (scalingDimension ε) D.cov M.P id v u
    (∀ X, IsPoly L 1 X → ∃ K : Activity σ hσ X, K.toFun = u'.R X) ∧
      RemainderSymmetry L 1 u'.R ∧ (RealInput L 0 u → RealInput L 1 u')
  /-- B12 的逐场复直线解析性，包含九阶内的任意方向导数。 -/
  stepAnalytic : ∀ (δ : ℝ) (u v : StepInput σ hσ) (w : WeightedKernels), 0 ≤ δ → δ ≤ 1 / 6 →
    CovarianceKernels L ε D.cov w →
    let domain := interior {z : ℂ | InStepRange L A A κ c ε gbar δ η (affineInput u v z)}
    let out := fun z => concreteStep L hL (scalingDimension ε) D.cov M.P id w (affineInput u v z)
    AnalyticOnNhd ℂ (fun z => (out z).g) domain ∧ AnalyticOnNhd ℂ (fun z => (out z).m) domain ∧
    ∀ X, IsPoly L 1 X → ∀ (φ : Field σ hσ X) (j : ℕ), j ≤ 9 →
      ∀ f : Fin j → Field σ hσ X,
        AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ j ((out z).R X) φ f) domain

/-- 附录 B 的分析估计，按 B0 的标准量词次序选择常数。 -/
structure BMSEstimates : Prop where
  /-- B5(ii) 的先验核界仅依赖 K₁。 -/
  estimates : ∀ K₁ > 0, ∃ Kᵥ > 0, ∀ (σ : ℕ) (hσ₄ : 4 ≤ σ) (A : ℝ), 0 < A →
    ∃ κmax > 0, ∀ κ ∈ Set.Ioc 0 κmax, ∃ κ'max > 0, κ'max ≤ κ ∧
    ∀ κ' ∈ Set.Ioc 0 κ'max, ∃ cmax > 0,
    ∀ cmin ctop : ℝ, 0 < cmin → cmin ≤ ctop → ctop ≤ cmax →
    ∃ K₀ > 0, ∃ Kγ : ℝ → ℝ, (∀ γ > 0, 0 < Kγ γ) ∧
    ∀ p : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) (hL : Odd L), L₀ ≤ L →
    ∃ Cₗ > 0, ∃ cₗ > 0, ∃ extractSmall > 0, ∃ extractRadius > 2,
    ∀ η ∈ Set.Icc (0 : ℝ) (3 / 16), ∃ εmax > 0, εmax < 1 ∧ A * εmax ≤ 1 ∧
    (L : ℝ) ^ εmax ≤ 2 ∧
    ∀ ε ∈ Set.Ioc 0 εmax, ∀ gbar ∈ Set.Ioc 0 (A * ε), ∀ c ∈ Set.Icc cmin ctop,
    ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D),
    let hσ : 2 ≤ σ := (by decide : 2 ≤ 4).trans hσ₄
    (∀ γ > 0, LocalEstimates K₁ K₀ Kᵥ Cₗ A κ κ' c γ (Kγ γ) σ L hσ ε gbar p D M) ∧
    StepEstimates K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius σ L hσ hL ε gbar p η D M

/-- B0 的复耦合条件包括两个实端点。 -/
theorem couplingRange_endpoints {A gbar δ : ℝ} (hA : 0 ≤ A) (hg : 0 < gbar) :
    InCouplingRange A gbar δ ((gbar / 2 : ℝ) : ℂ) 0 ∧
      InCouplingRange A gbar δ ((3 * gbar / 2 : ℝ) : ℂ) 0 := by
  have hm : ‖(0 : ℂ)‖ ≤ A * gbar ^ (2 - δ) := by
    rw [norm_zero]
    exact mul_nonneg hA (Real.rpow_nonneg hg.le _)
  refine ⟨⟨?_, hm⟩, ⟨?_, hm⟩⟩ <;>
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩

/-- 零活动度的逐场喷射为零。 -/
@[simp] theorem fieldJet_zero {X : Finset Blk} (h : ℝ) (φ : Field σ hσ X) :
    fieldJet h (fun _ => 0) φ = 0 := by
  simp [fieldJet, activityJet, iteratedFDeriv_fun_zero, sharp]

/-- 零活动度的两种带权聚合物范数同时为零。 -/
theorem zeroPolymerNorms (L j : ℕ) (p h κ : ℝ) :
    globalFieldNorm (σ := σ) (hσ := hσ) L j p h κ (fun _ _ => 0) = 0 ∧
      globalZeroNorm (σ := σ) (hσ := hσ) L j p h (fun _ _ => 0) = 0 := by
  classical
  simp [globalFieldNorm, globalZeroNorm, fieldNorm, zeroFieldNorm, polymerNorm]

end ConformalPhi4.BMS
