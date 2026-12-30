import ConformalPhi4.Volume.Parameters
import ConformalPhi4.Volume.Background

/-! C 线甲乙对接。这里的层号是轨道时间，所有聚合物已经重标到零层。
有限体积的左端只取固定 n,m 的 q 极限。右端的每个对象由无穷格数据定义。 -/
open MeasureTheory Filter Topology Finset
open scoped SchwartzMap
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Polymer Volume Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}

abbrev Test := 𝓢(R3,ℝ)
def Layer (X : Finset Blk) := ∀ x ∈ X, x.lev = 0
def blocks (r : ℕ) := (box 0 r).image (Volume.block 0)

def Encloses (B : Finset Blk) (f : Test) : Prop :=
  ∀ x : E3, (∃ y ∈ tsupport f, dist (euclid x) y ≤ 1) → ∃ b ∈ B, x ∈ cube b.pos

def IsShift (D : DCutoff) (Δ Λ : ℝ) (f : Test) (H : Sm) : Prop :=
  ∀ x, (H : E3 → ℝ) x = ∫ y, D.P Δ 1 Λ (euclid x - y) * f y

def variance (D : DCutoff) (Δ : ℝ) (L n m : ℕ) (f : Test) :=
  ∫ x, f x * ∫ y, D.P Δ ((L:ℝ)^m)⁻¹ ((L:ℝ)^n) (x-y) * f y

def potentialAt (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) : Data A :=
  fun _ φ => potential Set.univ (A.input g μ i).g (A.input g μ i).m
    ((A.J.D.C : E3 → ℝ) 0) φ

def move (A : D.Dynamics P ε) (H : Sm) (w : Data A) : Data A :=
  fun X φ => w X (φ + restrictSmooth A.S.rg.σ A.S.rg.hσ X H)

def readAt (A : D.Dynamics P ε) (w : Data A) {X : Finset Blk}
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) (Y : Finset Blk) : ℂ :=
  if h : Y ⊆ X then w Y (restrictField h φ) else 0

def unitMark (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (B : Finset Blk) : Data A :=
  fun X φ => Ins.unitA (Tch P.L) X
    (fun x => Complex.exp (-readAt A (potentialAt A g μ i) φ {x}))
    (readAt A (A.bulkInput g μ i) φ) B X

/-- §3 unitmerge。在插入支集 Y 的补集上收集接触 B 的背景聚合物。
即使锚块相离，Y 本身也可能接触 B。 -/
def contact (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (B : Finset Blk) (v : Data A) : Data A :=
  fun X φ => Ins.mergeAt (Tch P.L) X B
    (fun x => Complex.exp (-readAt A (potentialAt A g μ i) φ {x}))
    (readAt A (A.bulkInput g μ i) φ)
    (fun Y => if Apart (Tch P.L) Y B then 0 else readAt A v φ Y) X

def boxRatio (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (X : Finset Blk)
    (r : ℕ) (φ : Sm) : ℂ :=
  let eval := fun (w : Data A) Y => w Y (restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ)
  let out := Ins.gOut (Tch P.L) (blocks r)
    (fun x => Complex.exp (-eval (potentialAt A g μ i) {x})) (eval (A.bulkInput g μ i))
  out X / out ∅

def hole (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (X : Finset Blk) :=
  limUnder atTop (fun r => boxRatio A g μ i X r 0)

def terminal (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (w : Data A) : ℂ :=
  ∑' X, w X 0 * hole A g μ i X

def separate (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (w v : Data A) : ℂ :=
  ∑' Y, ∑' X, if Apart (Tch P.L) Y X then v Y 0 * w X 0 * hole A g μ i (Y ∪ X) else 0

def run (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (B : Finset Blk) (f : Test) (H : Sm) :=
  propagate A g μ n (f ∘ euclid) (move A H (unitMark A g μ n B))

def transform (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (B : Finset Blk) (f : Test) (H : Sm) :=
  Real.exp (variance D (scalingDimension ε) P.L n m f / 2) *
    (terminal A g μ (n+m) (run A g μ n B f H m)).re

/-- 无源走 n 步。接触部分先归并再移位，分离部分在末端只读取相离坐标。
每次合并项只走余下的 m-i-1 步。 -/
def inserted (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (B : Finset Blk)
    (f : Test) (H : Sm) (k : Data A) : ℂ :=
  let v := propagate A g μ 0 0 k n
  let u := propagate A g μ n 0 (move A H v)
  let w := run A g μ n B f H
  let j := sourceAt P.L (scalingDimension ε) (f ∘ euclid)
  let a := propagate A g μ n (j 0) (move A H (contact A g μ n B v)) m
  let z := fun i => relabelRemainder P.L 0 1
    (merge A g μ (n+i) (j i) (w i) (u i))
  (Real.exp (variance D (scalingDimension ε) P.L n m f / 2) : ℂ) *
    (separate A g μ (n+m) (w m) (u m) + terminal A g μ (n+m) a +
      ∑ i ∈ Finset.range m, terminal A g μ (n+m)
        (propagate A g μ (n+i+1) (j (i+1)) (z i) (m-i-1)))

/-- 裸 K₀=0，故有限支撑插入对裸密度的乘子是 k(X) exp(V₀(X)) 之和。 -/
def observable (A : D.Dynamics P ε) (g μ : ℝ) (S : Finset Blk) (k : Data A) (φ : Sm) :=
  ∑ X ∈ S.powerset, let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ X φ
                    k X ψ * Complex.exp (potentialAt A g μ 0 X ψ)

def SingleFormula (D : DCutoff) (P : Plan N) (ε : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g μ : ℝ), 0 < g → A.Critical g μ → ∀ (n m : ℕ)
    (f : Test), HasCompactSupport f → ∀ B, IsPoly P.L 0 B → Encloses B f →
    ∀ H, IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H →
    ∀ ν : ℕ → Measure (ConformalPhi4.Field R3),
      (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (ν q)) →
      Tendsto (fun q => ∫ φ, Real.exp (φ f) ∂ν q) atTop (𝓝 (transform A g μ n m B f H))

def InsertionFormula (D : DCutoff) (P : Plan N) (ε : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g μ : ℝ), 0 < g → A.Critical g μ → ∀ (n m : ℕ)
    (f : Test), HasCompactSupport f → ∀ B, IsPoly P.L 0 B → Encloses B f →
    ∀ H, IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H →
    ∀ (b : Blk) (S : Finset Blk) (k : Family A), Volume.Input A P.κ {b} k →
    (∀ X, ¬ X ⊆ S → ∀ φ, values k X φ = 0) →
    ∀ γ : ℕ → Measure Sm, (∀ q, D.Gaussian (scalingDimension ε) P.L (n+m) q (γ q)) →
    let Δ := scalingDimension ε
    let a := DCutoff.side P.L (n+m)
    let j := bareSource ((P.L:ℝ)^n) Δ f
    let F := fun q φ => observable A g μ S (values k) φ * gibbs D Δ g μ (a q) j φ
    (∀ᶠ q in atTop, Integrable (F q) (γ q)) →
    Tendsto (fun q => (∫ φ, F q φ ∂γ q) /
      (∫ φ, Real.exp (-D.V Δ g μ (a q) φ) ∂γ q : ℝ)) atTop
      (𝓝 (inserted A g μ n m B f H (values k)))

/-- 两个方向可支在同一有限块集的不同部分，距离下界用整个支集。
方向按逐块 C² 单位球归一化。 -/
def Direction (R : Finset Blk) (u : Sm) : Prop :=
  ∀ x : Blk, x.lev = 0 → C2 x.pos u ≤ if x ∈ R then 1 else 0

def d₁ (F : Sm → ℂ) (u : Sm) := deriv (fun t : ℝ => F (t • u)) 0
def d₂ (F : Sm → ℂ) (u v : Sm) :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => F (t • u + s • v)) 0) 0

def JetBound (F : ℕ → Sm → ℂ) (R : Finset Blk) (M : ℝ) : Prop :=
  ∀ u, Direction R u →
    (∃ z, Tendsto (fun r => d₁ (F r) u) atTop (𝓝 z) ∧ ‖z‖ ≤ M) ∧
    ∀ v, Direction R v →
      ∃ z, Tendsto (fun r => d₂ (F r) u v) atTop (𝓝 z) ∧ ‖z‖ ≤ M

def Gap (X Y : Finset Blk) (d : ℝ) := d = 0 ∨ (0 ≤ d ∧ BlockGap X Y d)

def connected (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (X Y : Finset Blk) (r : ℕ) (φ : Sm) :=
  boxRatio A g μ i (X ∪ Y) r φ - boxRatio A g μ i X r φ * boxRatio A g μ i Y r φ

/-- (3.4) 及其下的两阶导数。固定 L 后选择常数及 ε 区间。 -/
structure Terminal (A : D.Dynamics P ε) (g μ C : ℝ) (i : ℕ) : Prop where
  /-- (3.4) 下方，丢弃长团所得的无穷格比值。 -/
  limit : ∀ X, Layer X → Tendsto (fun r => boxRatio A g μ i X r 0) atTop (𝓝 (hole A g μ i X))
  /-- (3.4) 第一界。 -/
  bound : ∀ X, Layer X → ‖hole A g μ i X‖ ≤ 2^X.card
  /-- (3.4) 第二界。 -/
  close : ∀ X, Layer X → ‖hole A g μ i X - 1‖ ≤ C * ε * 2^X.card
  /-- (3.4) 第三界，仅对不交的洞。 -/
  pair : ∀ X Y, Layer X → Layer Y → Disjoint X Y → ∀ d, Gap X Y d →
    ‖hole A g μ i (X ∪ Y) - hole A g μ i X * hole A g μ i Y‖ ≤
      C * 2^(X.card + Y.card) * (2:ℝ)^(-d)
  /-- (3.4) 后的附加根。限制到 §6.1 相邻块对的有界扩大区。 -/
  jet : ∀ X R, Layer X → Layer R → R.card ≤ 216 → ∀ d, Gap X R d →
    JetBound (boxRatio A g μ i X) R (C * ε * 2^X.card * (2:ℝ)^(-d))
  /-- (3.4) 第三界的导数，保留两洞距离或方向支集至两洞的距离。 -/
  pairJet : ∀ X Y R, Layer X → Layer Y → Disjoint X Y → Layer R → R.card ≤ 216 →
    ∀ d, Gap X Y d ∨ Gap (X ∪ Y) R d →
    JetBound (connected A g μ i X Y) R (C * 2^(X.card + Y.card) * (2:ℝ)^(-d))

structure Input (D : DCutoff) (P : Plan N) : Prop where
  /-- ward_plan 单标记。§4 (4.1) 后的 m 步与末端求值，固定截断去体积。 -/
  single : ∀ᶠ ε in 𝓝[>] (0:ℝ), SingleFormula D P ε
  /-- ward_plan 带插入。§3 unitmerge、引理 3.2，§4 (4.1)，§5 首段。 -/
  insertion : ∀ᶠ ε in 𝓝[>] (0:ℝ), InsertionFormula D P ε
  /-- §3 (3.4) 及随后两句。C 可依赖 L，独立于 ε、轨道、层、洞与方向。 -/
  terminal : ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ),
    A.Critical g μ → ∀ i, Terminal A g μ C i

end
end ConformalPhi4.Limit
