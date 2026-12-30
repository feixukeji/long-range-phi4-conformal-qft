/-
附录 B 的 B12 的一步映射 `u = (g, μ, w, R) ↦ (g', μ', w', R')`，协方差 `(Γ, C, C⁺)` 任意。

`E : FSp F` 是场空间；第 `0` 层的块是 `L⁻¹` 单位的块，第 `1` 层的块是单位块，`φ` 是第 `1` 层的场，
第 `0` 层的取值就是 `φ_{L⁻¹}`。这里只有定义，逐条对应核实报告的 A11 与 B12。
-/
import ConformalPhi4.PairQ
import ConformalPhi4.PairStep

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}

/-- 本步与下一步的 Wick 协方差。 -/
structure Cov where
  C : E3 → ℝ
  Cp : E3 → ℝ

/-- 流的坐标 `u = (g, μ, w, R)`。 -/
structure Ust (𝔽 : Type*) where
  g : ℝ
  μ : ℝ
  w1 : E3 → ℝ
  w2 : E3 → ℝ
  w3 : E3 → ℝ
  R : Finset Blk → 𝔽 → ℝ

/-- 块集的质心。 -/
noncomputable def bar (X : Finset Blk) (ν : Fin 3) : ℝ := (∑ x ∈ X, (x.pos ν : ℝ)) / X.card

/-- 常数场与小集上的坐标场（以 `h` 为单位，范数 `≤ 1/2`，即 `h ≥ 16`）。 -/
structure Crd {F : Fld 𝔽 L} (E : FSp F) where
  one : 𝔽
  xc : Finset Blk → Fin 3 → 𝔽
  one_ev : ∀ y, E.ev y one = 1
  xc_ev : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ x ∈ X, ∀ y ∈ cb x, ∀ ν, E.ev y (xc X ν) = y ν - bar X ν
  one_le : ∀ x : Blk, x.lev = 0 → F.p x one ≤ 1 / 2
  xc_le : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ x ∈ X, ∀ ν, F.p x (xc X ν) ≤ 1 / 2

namespace FSp

variable {F : Fld 𝔽 L} (E : FSp F) (T : Crd E)

/-- `C_L^p - (C⁺)^p`，`C_L(x) = L^{2[φ]} C(L x)`。 -/
noncomputable def vp (D : Cov) (p : ℕ) (x : E3) : ℝ :=
  ((L : ℝ) ^ (2 * E.dφ) * D.C ((L : ℝ) • x)) ^ p - D.Cp x ^ p

/-- `(C⁺)_{L⁻¹}(0)`：`Ṽ` 的 Wick 常数。 -/
noncomputable def ct (D : Cov) : ℝ := (L : ℝ) ^ (-(2 * E.dφ)) * D.Cp 0

/-- `g_L = L^ε g`，`ε = 3 - 4[φ]`。 -/
noncomputable def gL (U : Ust 𝔽) : ℝ := (L : ℝ) ^ (3 - 4 * E.dφ) * U.g

/-- `R^♯(X, φ) = ∫ dμ_Γ(ζ) R(X, ζ + φ)`。 -/
noncomputable def Rsh {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → 𝔽) (U : Ust 𝔽) (X : Finset Blk)
    (φ : 𝔽) : ℝ := ∫ ω, U.R X (ζ ω + φ) ∂P

section alpha

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → 𝔽) (U : Ust 𝔽) (D : Cov) (X : Finset Blk)

/-- `D^m R^♯(X, 0; f, …, f)`。 -/
noncomputable def rj (f : 𝔽) (m : ℕ) : ℝ := (iteratedDeriv m (Fld.ln (Rsh P ζ U X) 0 f) 0).re

/-- `Ṽ(X, 0)`、`V₂`、`V₄`。 -/
noncomputable def V0 : ℝ := X.card * (3 * U.g * E.ct D ^ 2 - U.μ * E.ct D)
noncomputable def V2 : ℝ := 2 * X.card * (U.μ - 6 * U.g * E.ct D)
noncomputable def V4 : ℝ := 24 * X.card * U.g

variable {E}

noncomputable def al0 : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * rj P ζ U X T.one 0

noncomputable def al2 : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * (1 / 2) *
  (rj P ζ U X T.one 2 + rj P ζ U X T.one 0 * E.V2 U D X)

noncomputable def al4 : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * (1 / 24) *
  (rj P ζ U X T.one 4 + 6 * rj P ζ U X T.one 2 * E.V2 U D X + rj P ζ U X T.one 0 * V4 U X +
    3 * rj P ζ U X T.one 0 * E.V2 U D X ^ 2)

/-- `D²R^♯(X, 0; 1, x_ν - x̄_ν)`，用极化写成沿直线的导数。 -/
noncomputable def al1 (ν : Fin 3) : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * (1 / 2) *
  (rj P ζ U X (T.one + T.xc X ν) 2 - rj P ζ U X T.one 2 - rj P ζ U X (T.xc X ν) 2)

end alpha

/-- `L`-闭包等于 `W` 的小集。 -/
noncomputable def clos (L : ℕ) (W : Finset Blk) : Finset (Finset Blk) :=
  (kids L W).powerset.filter fun X => IsPoly L 0 X ∧ X.card ≤ 8 ∧ X.image (up (L := L)) = W

section step

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → 𝔽) (U : Ust 𝔽) (D : Cov)

variable {E}

/-- `F_R(W, ·)` 的系数（`φ⁴, φ², φ ∂_ν φ, 1`）。 -/
noncomputable def aR (W : Finset Blk) (x : Blk) (i : Fin 6) : ℝ :=
  ∑ X ∈ (clos L W).filter (fun X => x ∈ X),
    ![al4 T P ζ U D X, al2 T P ζ U D X, al1 T P ζ U D X 0, al1 T P ζ U D X 1, al1 T P ζ U D X 2, al0 T P ζ U D X] i

variable (E)

/-- `∫_{y : (x, y) ∈ W̃} v^{(p)}(x - y) dy`。 -/
noncomputable def csec (p : ℕ) (W : Finset Blk) (x : E3) : ℝ := ∫ y in {y | (x, y) ∈ tX W}, E.vp D p (x - y)

/-- `F_Q(W, ·)` 的系数：`g_L² {36 c₂ :φ⁴: + 48 c₃ :φ²: + 12 c₄}`，`:·:` 相对 `C⁺`。 -/
noncomputable def aQ (W : Finset Blk) (x : E3) : Fin 6 → ℝ :=
  ![36 * E.gL U ^ 2 * E.csec D 2 W x,
    48 * E.gL U ^ 2 * E.csec D 3 W x - 6 * D.Cp 0 * (36 * E.gL U ^ 2 * E.csec D 2 W x), 0, 0, 0,
    3 * D.Cp 0 ^ 2 * (36 * E.gL U ^ 2 * E.csec D 2 W x) - D.Cp 0 * (48 * E.gL U ^ 2 * E.csec D 3 W x) +
      12 * E.gL U ^ 2 * E.csec D 4 W x]

variable {E}

/-- `F₀(W, l)`：`F(W, l)` 写成 `C⁺`-Wick 幂之后的常数项。 -/
noncomputable def F0 (W : Finset Blk) (l : Blk) : ℝ :=
  12 * E.gL U ^ 2 * (∫ x in cb l, E.csec D 4 W x) +
    ∑ X ∈ clos L W, ∑ _x ∈ X.filter (fun x => up (L := L) x = l),
      (al0 T P ζ U D X + E.ct D * al2 T P ζ U D X + 3 * E.ct D ^ 2 * al4 T P ζ U D X)

/-- `V_{F₀}(l)`，`l` 是第 `1` 层的块。 -/
noncomputable def E0 (l : Blk) : ℝ := if l.lev = 1 then ∑ W ∈ sm L l, F0 T P ζ U D W l else 0

/-- 抽取函数 `F(W, l) = F_Q + F_R = F₀ + F₁`，`l` 是第 `1` 层的块。 -/
noncomputable def Fx (W : Finset Blk) (l : Blk) (φ : 𝔽) : ℝ :=
  if l.lev = 1 then E.Fl l (E.aQ U D W) (aR T P ζ U D W) φ else 0

variable (E)

/-- `K = Q(·; C, w, g) e^{-V} + R`。 -/
noncomputable def Kf (X : Finset Blk) (φ : 𝔽) : ℝ :=
  E.QV 0 X ⟨D.C, U.w1, U.w2, U.w3⟩ U.g U.μ φ + U.R X φ

variable {E}

/-- `K' = ℰ(S(K), F₀, F₁)`；`nextK` 的抽取函数是 `F = F₀ + F₁`，再除以 `∏ e^{V_{F₀}}`。 -/
noncomputable def Kn : Finset Blk → 𝔽 → ℝ :=
  nextK L P ζ (fun x => E.loc x (cV U.g U.μ (D.C 0))) (fun x => E.loc x (cV U.g U.μ (E.ct D)))
    (Fx T P ζ U D) (E0 T P ζ U D) (E.Kf U D)

/-- 原点处的单位块。 -/
def Δ₀ : Blk := ⟨0, 0⟩

/-- `α₄`、`α₂`。 -/
noncomputable def A4 : ℝ := (L : ℝ) ^ (3 - 4 * E.dφ) * ∑ X ∈ sm L Δ₀, al4 T P ζ U D X
noncomputable def A2 : ℝ := (L : ℝ) ^ (3 - 2 * E.dφ) * ∑ X ∈ sm L Δ₀, al2 T P ζ U D X

/-- `g' = L^ε g - L^{2ε} a g² - α₄`，`a = 36 ∫ v^{(2)}`。 -/
noncomputable def gn : ℝ := E.gL U - 36 * (∫ x, E.vp D 2 x) * E.gL U ^ 2 - A4 T P ζ U D

/-- `μ' = L^{(3+ε)/2} μ - L^{2ε} b g² - α₂ - 6 C⁺(0) α₄`，`b = 48 ∫ v^{(3)}`。 -/
noncomputable def μn : ℝ := (L : ℝ) ^ (3 - 2 * E.dφ) * U.μ - 48 * (∫ x, E.vp D 3 x) * E.gL U ^ 2 -
  A2 T P ζ U D - 6 * D.Cp 0 * A4 T P ζ U D

variable (E)

/-- `w' = v + w_L`，与 `C⁺` 合写。 -/
noncomputable def cwn : CW where
  C := D.Cp
  w1 := fun x => E.vp D 1 x + (L : ℝ) ^ (2 * E.dφ) * U.w1 ((L : ℝ) • x)
  w2 := fun x => E.vp D 2 x + (L : ℝ) ^ (4 * E.dφ) * U.w2 ((L : ℝ) • x)
  w3 := fun x => E.vp D 3 x + (L : ℝ) ^ (6 * E.dφ) * U.w3 ((L : ℝ) • x)

variable {E}

/-- `R' = K' - Q(·; C⁺, w', g') e^{-V'}`。 -/
noncomputable def Rn (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  Kn T P ζ U D Z φ - E.QV 1 Z (E.cwn U D) (gn T P ζ U D) (μn T P ζ U D) φ

end step

end FSp

end

end Flow

end ConformalPhi4
