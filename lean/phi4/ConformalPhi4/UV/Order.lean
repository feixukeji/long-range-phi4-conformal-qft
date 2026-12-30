import ConformalPhi4.BMSEstimates

/-! 附录的阶数参数。活动度、两个场范数和两个双场范数
使用同一个 n。裸步及其低阶抽取系数无需改动。 -/
open Set Finset MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
namespace Order
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

structure Activity (n σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) where
  toFun : Field σ hσ X → ℂ
  smooth : ContDiff ℝ n toFun
  finiteSharp : ∀ j ≤ n, ∀ φ, sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j toFun φ) ≠ ⊤
  continuousSharp : ∀ j ≤ n, ∀ φ, Tendsto
    (fun ψ => sharp (directionNorm σ hσ X)
      (iteratedFDeriv ℝ j toFun ψ - iteratedFDeriv ℝ j toFun φ)) (𝓝 φ) (𝓝 0)

instance {n : ℕ} : CoeFun (Activity n σ hσ X) (fun _ => Field σ hσ X → ℂ) := ⟨Activity.toFun⟩

def fieldJet (n : ℕ) (h : ℝ) (K : Field σ hσ X → ℂ) (φ : Field σ hσ X) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (n+1),
    ENNReal.ofReal (h ^ j / j.factorial) *
      sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ j K φ)

def fieldNorm (n : ℕ) (h κ : ℝ) (K : Field σ hσ X → ℂ) : ℝ≥0∞ :=
  ⨆ φ, fieldJet n h K φ / ENNReal.ofReal (largeReg κ φ)

def zeroFieldNorm (n : ℕ) (h : ℝ) (K : Field σ hσ X → ℂ) : ℝ≥0∞ := fieldJet n h K 0

def jointNorm (n : ℕ) (h κ α : ℝ) (K : Field σ hσ X → Field σ hσ X → ℂ) : ℝ≥0∞ :=
  ⨆ ζ, ⨆ φ, fieldJet n h (K ζ) φ / ENNReal.ofReal (jointReg κ α ζ φ)

def fluctNorm (n : ℕ) (h κ α : ℝ) (K : Field σ hσ X → Field σ hσ X → ℂ) : ℝ≥0∞ :=
  ⨆ ζ, zeroFieldNorm n h (K ζ) / ENNReal.ofReal (fluctReg κ α ζ)

/-- B0 的两种聚合物范数。 -/
noncomputable def globalFieldNorm (n : ℕ) (L j : ℕ) (p h κ : ℝ)
    (K : ∀ X : Finset Blk, Field σ hσ X → ℂ) : ℝ≥0∞ :=
  polymerNorm L j p (fun X => fieldNorm n h κ (K X))

noncomputable def globalZeroNorm (n : ℕ) (L j : ℕ) (p h : ℝ)
    (K : ∀ X : Finset Blk, Field σ hσ X → ℂ) : ℝ≥0∞ :=
  polymerNorm L j p (fun X => zeroFieldNorm n h (K X))

/-- B3 的某一势的两种逐场界。 -/
def StablePotential (n : ℕ) {X : Finset Blk} (h hstar gbar : ℝ) (Y : Set E3)
    (V : Field σ hσ X → ℂ) : Prop :=
  ∀ φ,
    fieldJet n h (fun ψ => Complex.exp (-V ψ)) φ ≤
      ENNReal.ofReal (2 ^ positiveBlocks X Y * Real.exp (-(gbar / 4) * quarticOn Y φ)) ∧
    fieldJet n hstar (fun ψ => Complex.exp (-V ψ)) φ ≤ (2 : ℝ≥0∞) ^ positiveBlocks X Y

/-- B1–B6 的局部分析估计。外层接口按 B0 的次序选其参数。 -/
structure LocalEstimates (n : ℕ) (K₁ K₀ Kᵥ Cₗ A κ κ' c γ γK : ℝ) (σ L : ℕ) (hσ : 2 ≤ σ)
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
    ∀ (ζ : Field σ hσ X) (j : ℕ), j ≤ n →
    directionNorm σ hσ X ζ ^ j ≤
      K₀ * (fluctuationStrength L ε κ') ^ (-(j : ℝ) / 2) *
        fluctReg κ (fluctuationStrength L ε κ') ζ
  /-- B2(ii)。K₀(γ) 由 γ 和 B0 中 L 以前的常数决定。 -/
  pointwiseField : ∀ (Z : Finset Blk) (i : ℕ), IsPoly L i Z → Z.card ≤ 8 →
    ∀ (Y : Set E3), MeasurableSet Y → Y ⊆ blockRegion Z →
      (1 / 2 : ℝ≥0∞) ≤ volume (blockRegion Z \ Y) →
    ∀ (φ : Field σ hσ Z) (j : ℕ), j ≤ n →
      directionNorm σ hσ Z φ ^ j ≤ γK * gbar ^ (-(j : ℝ) / 4) *
        Real.exp (γ * gbar * quarticOn (blockRegion Z \ Y) φ) * largeReg κ φ
  /-- B3。两种导数半径下的三种 Wick 势。 -/
  stability : ∀ (X : Finset Blk) (i : ℕ), (∀ x ∈ X, x.lev = i) →
    ∀ Y : Set E3, MeasurableSet Y → Y ⊆ blockRegion X →
    ∀ g m, InCouplingRange A gbar (1 / 6) g m →
      let h := activityRadius c gbar
      let hstar := referenceRadius L ε
      let ct := (L : ℝ) ^ (-(3 - ε) / 2) * (D.Cp : E3 → ℝ) 0
      StablePotential n (hσ := hσ) (X := X) h hstar gbar Y (potential Y g m ((D.C : E3 → ℝ) 0)) ∧
      StablePotential n (hσ := hσ) (X := X) h hstar gbar Y (potential Y g m ct) ∧
      StablePotential n (hσ := hσ) (X := X) h hstar gbar Y (potential Y
        (((L : ℝ) ^ ε : ℝ) * g) (((L : ℝ) ^ ((3 + ε) / 2) : ℝ) * m) ((D.Cp : E3 → ℝ) 0))
  /-- B4。Cₗ 可依赖 L 和前序参数。 -/
  pBound : ∀ (l : Blk) (g m : ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 6 →
    InCouplingRange A gbar δ g m →
    let f := localP (σ := σ) (hσ := hσ) (l := l) g m ((D.C : E3 → ℝ) 0)
      ((L : ℝ) ^ (-(3 - ε) / 2) * (D.Cp : E3 → ℝ) 0)
    jointNorm n (activityRadius c gbar) κ (fluctuationStrength L ε κ') f ≤
      ENNReal.ofReal (Cₗ * gbar ^ (1 / 4 : ℝ)) ∧
    fluctNorm n (referenceRadius L ε) κ (fluctuationStrength L ε κ') f ≤
      ENNReal.ofReal (Cₗ * gbar)
  /-- B5(i)。Cₗ 还可依赖 p。 -/
  qBound : ∀ (i : ℕ) (g m : ℂ) (w : WeightedKernels), InCouplingRange A gbar (1 / 6) g m →
    w.kernelNorm ≤ A →
    let K := fun X (φ : Field σ hσ X) => localQ L i g D.C w φ *
      Complex.exp (-potential Set.univ g m ((D.C : E3 → ℝ) 0) φ)
    globalFieldNorm n L i p (activityRadius c gbar) κ K ≤ ENNReal.ofReal (Cₗ * gbar ^ (1 / 2 : ℝ)) ∧
    globalZeroNorm n L i p (referenceRadius L ε) K ≤ ENNReal.ofReal (Cₗ * gbar ^ 2)
  /-- B5(ii)。Kᵥ 只依赖 K₁。 -/
  vBound : ∃ v : WeightedKernels, CovarianceKernels L ε D.cov v ∧ v.kernelNorm ≤ Kᵥ
  /-- B6(i)。K₀ 与 L、ε、ḡ 无关。 -/
  taylorFluctuation : ∀ (i : ℕ) (X : Finset Blk), IsPoly L i X →
    ∀ K : Activity n σ hσ X,
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let size := zeroFieldNorm n hstar K + ENNReal.ofReal ((hstar / h) ^ n) * fieldNorm n h κ K
    size ≠ ⊤ →
      (∀ φ, Integrable (fun ζ => K (restrictSmooth σ hσ X ζ + φ)) M.P) ∧
      ContDiff ℝ n (fun φ => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂M.P) ∧
      (∀ ζ, fieldJet n hstar K ζ ≤
        ENNReal.ofReal (K₀ * fluctReg κ (fluctuationStrength L ε κ') ζ) * size) ∧
      zeroFieldNorm n hstar (fun φ => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂M.P) ≤
        ENNReal.ofReal (K₀ * 2 ^ X.card) * size
  /-- B6(ii)，即 (5.60)。K₀(γ) 的依赖同 B2(ii)。 -/
  taylorField : ∀ (Z : Finset Blk) (i : ℕ), IsPoly L i Z → Z.card ≤ 8 →
    ∀ Y : Set E3, MeasurableSet Y → Y ⊆ blockRegion Z →
      (1 / 2 : ℝ≥0∞) ≤ volume (blockRegion Z \ Y) →
    ∀ (K : Activity n σ hσ Z) (h' : ℝ), activityRadius c gbar ≤ h' →
    ∀ φ,
      let h := activityRadius c gbar
      let size := zeroFieldNorm n h K + ENNReal.ofReal ((h / h') ^ n) *
        ⨆ ψ, fieldJet n h' K ψ / ENNReal.ofReal (regulatorOn κ Y ψ)
      size ≠ ⊤ →
      fieldJet n h K φ ≤ ENNReal.ofReal
        (γK * Real.exp (γ * gbar * quarticOn (blockRegion Z \ Y) φ) * largeReg κ φ) * size

/-- B9 允许随涨落与外场分别变化的活动度。 -/
abbrev DoubleActivity (n : ℕ) (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) :=
  Field σ hσ X → Activity n σ hσ X

/-- B9 的一般涨落步。候选组的几何与 B12 使用同一个有限和。 -/
noncomputable def fluctuationFor (n : ℕ) (L : ℕ) (hL : Odd L) (ε : ℝ) (D : Cov)
    (P : Measure Sm) (g m : ℂ) (K : ∀ X, DoubleActivity n σ hσ X)
    (p : ∀ l : Blk, DoubleActivity n σ hσ {l}) (Z : Finset Blk) (φ : Field σ hσ Z) : ℂ := by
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



/-- B11 的一般抽取。只评价目标聚合物中各块与子聚合物上的场。 -/
noncomputable def extractionFor (n : ℕ) (L : ℕ) (ε : ℝ) (D : Cov) (g m : ℂ)
    (K : ∀ X, Activity n σ hσ X) (F₀ : Finset Blk → Blk → ℂ)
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


/-- B12 中的同一组输入盒条件。 -/
structure InStepRange (n : ℕ) (L : ℕ) (A Rmax κ c ε gbar δ η : ℝ) (u : StepInput σ hσ) : Prop where
  couplings : InCouplingRange A gbar δ u.g u.m
  kernels : u.w.kernelNorm ≤ A
  symmetry : RemainderSymmetry L 0 u.R
  support : SupportedOnPolymers L 0 u.R
  regular : ∀ X, IsPoly L 0 X → ∃ K : Activity n σ hσ X, K.toFun = u.R X
  activity : globalFieldNorm n L 0 0 (activityRadius c gbar) κ u.R ≤
    ENNReal.ofReal (Rmax * gbar ^ (3 / 4 - η))
  zeroActivity : globalZeroNorm n L 0 0 (referenceRadius L ε) u.R ≤
    ENNReal.ofReal (Rmax * gbar ^ (11 / 4 - η))

/-- B9、B11、B12 的分析估计。在最外层按 B0 依赖次序提供常数。 -/
structure StepEstimates (n : ℕ) (K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius : ℝ)
    (σ L : ℕ) (hσ : 2 ≤ σ) (hL : Odd L) (ε gbar p η : ℝ)
    (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D) : Prop where
  /-- B9。零场界另外要求每个双场活动度有有限的全场范数，以便在零场附近对积分求导。 -/
  fluctuationBound : ∀ g m, InCouplingRange A gbar (1 / 6) g m →
    ∀ (K : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l}),
    (∀ X, ¬ IsPoly L 0 X → ∀ ζ φ, K X ζ φ = 0) →
    (∀ X, IsPoly L 0 X → ∀ φ : Field σ hσ X,
      Measurable (fun ζ : Sm => K X (restrictSmooth σ hσ X ζ) φ)) →
    (∀ l : Blk, l.lev = 0 → ∀ φ : Field σ hσ {l},
      Measurable (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ)) →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let α := fluctuationStrength L ε κ'
    let s := polymerNorm L 0 0 (fun X => jointNorm n h κ α fun ζ φ => K X ζ φ) +
      ⨆ l : {l : Blk // l.lev = 0}, jointNorm n h κ α fun ζ φ => P l.val ζ φ
    let sstar := polymerNorm L 0 0 (fun X => fluctNorm n hstar κ α fun ζ φ => K X ζ φ) +
      ⨆ l : {l : Blk // l.lev = 0}, fluctNorm n hstar κ α fun ζ φ => P l.val ζ φ
    let S := fluctuationFor n L hL ε D.cov M.P g m K P
    (s ≤ ENNReal.ofReal cₗ →
      globalFieldNorm n L 1 p h κ S ≤ ENNReal.ofReal Cₗ * s) ∧
    ((∀ X, IsPoly L 0 X → jointNorm n h κ α (fun ζ φ => K X ζ φ) ≠ ⊤) →
      (∀ l : Blk, l.lev = 0 → jointNorm n h κ α (fun ζ φ => P l ζ φ) ≠ ⊤) →
      sstar ≤ ENNReal.ofReal cₗ →
      globalZeroNorm n L 1 p hstar S ≤ ENNReal.ofReal Cₗ * sstar)
  /-- B11。抽取半径下界、输入小量常数由 L、p 和前序参数决定。 -/
  extractionBound : ∀ g m, InCouplingRange A gbar (1 / 6) g m →
    ∀ (K : ∀ X, Activity n σ hσ X) (F₀ : Finset Blk → Blk → ℂ)
      (F₁ : ∀ (_W : Finset Blk) (l : Blk), Activity n σ hσ {l}) (R : ℝ),
      SupportedOnPolymers L 1 (fun X => K X) →
      extractRadius ≤ R →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let f := fun W l φ => (F₁ W l) φ
    let E := extractionFor n L ε D.cov g m K F₀ f
    let t := globalFieldNorm n L 1 (p + 4) h κ (fun X => K X)
    let tstar := globalZeroNorm n L 1 (p + 4) hstar (fun X => K X)
    (ExtractionStable L ε R D.cov g m F₀ f (fun _ => fieldNorm n h κ) →
      t ≤ ENNReal.ofReal extractSmall →
      globalFieldNorm n L 1 p h κ E ≤ ENNReal.ofReal K₀ * (t + ENNReal.ofReal (Cₗ / R))) ∧
    (ExtractionStable L ε R D.cov g m F₀ f (fun _ => zeroFieldNorm n hstar) →
      tstar ≤ ENNReal.ofReal extractSmall →
      globalZeroNorm n L 1 p hstar E ≤ ENNReal.ofReal K₀ * (tstar + ENNReal.ofReal (Cₗ / R)))
  /-- B11 末句。对实际 B12 抽取函数的两种半径分别验证稳定性。 -/
  extractionStability : ∀ (δ : ℝ) (u : StepInput σ hσ), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange n L A A κ c ε gbar δ η u →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let R := cₗ * gbar⁻¹
    let Rstar := cₗ * (gbar ^ 2)⁻¹
    extractRadius ≤ R ∧ extractRadius ≤ Rstar ∧
    ExtractionStable L ε R D.cov u.g u.m (stepF₀ L ε D.cov M.P u)
      (stepF₁ L ε D.cov M.P u) (fun _ => fieldNorm n h κ) ∧
    ExtractionStable L ε Rstar D.cov u.g u.m (stepF₀ L ε D.cov M.P u)
      (stepF₁ L ε D.cov M.P u) (fun _ => zeroFieldNorm n hstar)
  /-- B12 的 α₄、α₂、a、b 和真空能界。K₀ 在 L 以前固定，Cₗ 在 L 以后固定。 -/
  stepCoefficients : ∀ (δ : ℝ) (u : StepInput σ hσ), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange n L A A κ c ε gbar δ η u →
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
    InStepRange n L A A κ c ε gbar δ η u → CovarianceKernels L ε D.cov v →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let size := globalFieldNorm n L 0 0 h κ u.R
    let nstar := globalZeroNorm n L 0 0 hstar u.R
    let u' := concreteStep L hL (scalingDimension ε) D.cov M.P id v u
    globalFieldNorm n L 1 0 h κ u'.R ≤
      ENNReal.ofReal (K₀ * (L : ℝ) ^ (-(1 - ε) / 2)) * size + ENNReal.ofReal (Cₗ * gbar ^ (3 / 4 : ℝ)) ∧
    globalZeroNorm n L 1 0 hstar u'.R ≤
      ENNReal.ofReal (K₀ * (L : ℝ) ^ (-(1 - ε) / 2)) *
        (nstar + ENNReal.ofReal (Cₗ * gbar ^ (9 / 4 : ℝ)) * size) + ENNReal.ofReal (Cₗ * gbar ^ (11 / 4 : ℝ))
  /-- B12 的活动度类、对称性及实值保持。 -/
  stepRegularity : ∀ (δ : ℝ) (u : StepInput σ hσ) (v : WeightedKernels), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange n L A A κ c ε gbar δ η u → CovarianceKernels L ε D.cov v →
    let u' := concreteStep L hL (scalingDimension ε) D.cov M.P id v u
    (∀ X, IsPoly L 1 X → ∃ K : Activity n σ hσ X, K.toFun = u'.R X) ∧
      RemainderSymmetry L 1 u'.R ∧ (RealInput L 0 u → RealInput L 1 u')
  /-- B12 的逐场复直线解析性，包含 n 阶内的任意方向导数。 -/
  stepAnalytic : ∀ (δ : ℝ) (u v : StepInput σ hσ) (w : WeightedKernels), 0 ≤ δ → δ ≤ 1 / 6 →
    CovarianceKernels L ε D.cov w →
    let domain := interior {z : ℂ | InStepRange n L A A κ c ε gbar δ η (affineInput u v z)}
    let out := fun z => concreteStep L hL (scalingDimension ε) D.cov M.P id w (affineInput u v z)
    AnalyticOnNhd ℂ (fun z => (out z).g) domain ∧ AnalyticOnNhd ℂ (fun z => (out z).m) domain ∧
    ∀ X, IsPoly L 1 X → ∀ (φ : Field σ hσ X) (j : ℕ), j ≤ n →
      ∀ f : Fin j → Field σ hσ X,
        AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ j ((out z).R X) φ f) domain

end
end Order

/-- 附录 B 的分析估计，按 B0 的标准量词次序选择常数。 -/
structure BMSEstimatesOrder (n : ℕ) : Prop where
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
    (∀ γ > 0, Order.LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c γ (Kγ γ) σ L hσ ε gbar p D M) ∧
    Order.StepEstimates n K₁ K₀ Cₗ A κ κ' c cₗ extractSmall extractRadius σ L hσ hL ε gbar p η D M

end ConformalPhi4.BMS
