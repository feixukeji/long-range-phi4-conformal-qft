import ConformalPhi4.Main
import ConformalPhi4.Dichotomy
import ConformalPhi4.TheoremDStatement

/-! §3–6. Local estimates at fixed L and ε. Constants are parameters, shared
across the family of scales, sources with the prescribed bounds, and positions.
All coordinates below are real. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract

def η : ℝ := 1 / 50
def shell (L Δ : ℝ) := L ^ (-Δ)
def rate (L Δ : ℝ) := L ^ (-Δ + η)
def reach (L R : ℝ) (i : ℕ) := (2 : ℝ) ^ (-(R / L^i) / (8 * L))
def sourceSize (L Δ : ℝ) (f : 𝓢(R3, ℝ)) (i : ℕ) :=
  shell L Δ ^ i * ∫ x, |f x|

/-- The zero-field jet is only a seminorm. The full norm is N_h. -/
structure Layer (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  star : Seminorm ℝ X
  even : X →ₗ[ℝ] X
  proj : ∀ x, even (even x) = even x
  reflection : Submodule ℝ X
  unit : X
  unit_even : even unit = unit
  null : Submodule ℝ X
  value : X →ₗ[ℝ] ℝ
  eval_bound : ∀ v, |value v| ≤ star v
  eval_even : ∀ v, value (even v) = value v
  eval_null : null ≤ LinearMap.ker value
  eval_unit : value unit = 1

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
def Layer.mix (l : Layer X) (ε : ℝ) (v : X) := max (l.star v) (ε^2 * ‖v‖)

/-- Raw one-step bounds, before changing representatives. K is absolute,
C depends on L and B on L and the source budget. -/
structure Transport (l l' : Layer X) (K C B ε t : ℝ) where
  free : X →ₗ[ℝ] X
  main : X →ₗ[ℝ] X
  change : X →ₗ[ℝ] X
  parity : ∀ v, free (l.even v) = l'.even (free v)
  reflect : ∀ v ∈ l.reflection, free v ∈ l'.reflection
  preserve : free l.unit - l'.unit ∈ l'.null
  main_h : ∀ v, ‖main v‖ ≤ K * ‖v‖
  main_star : ∀ v, l'.star (main v) ≤ K * (l.star v + C * ε ^ (9/4:ℝ) * ‖v‖)
  err_h : ∀ v, ‖free v - main v‖ ≤ C * ε ^ (1/4:ℝ) * ‖v‖
  err_star : ∀ v, l'.star (free v - main v) ≤ C * ε * (l.star v + C * ε ^ (9/4:ℝ) * ‖v‖)
  src : ∀ (p : X → ℝ) (p' : X → ℝ),
    (p = (‖·‖) ∧ p' = (‖·‖)) ∨ (p = l.mix ε ∧ p' = l'.mix ε) →
    ∀ v, p' (change v) ≤ B * t * p v ∧
    p' (l'.even (change (l.even v)) +
      (change (v - l.even v) - l'.even (change (v - l.even v)))) ≤ B * t^2 * p v
  centered : l'.mix ε (change l.unit) ≤ B * ε * t

/-- First row of Lemma 3.3 after collapse. On a small mark the
source-independent representative is common to both norms. -/
structure ConstantPart {l l' : Layer X} {K C B ε t : ℝ}
    (T : Transport l l' K C B ε t) (r re : ℝ) where
  scalar : X →ₗ[ℝ] ℝ
  rest : X →ₗ[ℝ] X
  exact_step : ∀ v, T.free v - (scalar v • l'.unit + rest v) ∈ l'.null
  scalar_even : ∀ v, scalar (l.even v) = scalar v
  rest_parity : ∀ v, rest (l.even v) = l'.even (rest v)
  bound : ∀ v, |scalar v| ≤ C * l.mix ε v ∧ |scalar v| ≤ C * ‖v‖ ∧
    ‖rest v‖ ≤ r * ‖v‖ ∧ l'.mix ε (rest v) ≤ r * l.mix ε v
  even_gain : ∀ v, l.even v = v → ‖rest v‖ ≤ re * ‖v‖

/-- Bilinear separated term and the connected activity. The evaluation
on the left includes one more integration than that on the right. -/
structure Holes (l l' : Layer X) (ε C gain : ℝ) (S T : X →ₗ[ℝ] X) where
  pair : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  next : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  joined : X →ₗ[ℝ] X →ₗ[ℝ] X
  restrict : X →ₗ[ℝ] X
  separate : Prop
  contact : ¬separate → next = 0
  split : ∀ u v, pair u v = next (S u) (T v) + l'.value (joined u v)
  merge_h : ∀ u v, ‖joined u v‖ ≤ C * gain * ‖u‖ * ‖v‖
  merge_mix : ∀ u v, l'.mix ε (joined u v) ≤ C * gain * ‖u‖ * l.mix ε v
  unit_hole : ∀ v, next l'.unit v = l'.value v - l'.value (restrict v)
  restriction : ∀ v, |l'.value (restrict v)| ≤ C * gain * ‖v‖
  connected : ∀ u v, |next u v - l'.value u * l'.value v| ≤ C * gain * ‖u‖ * ‖v‖

/-- Scalar consequences of one constant projection, for either N_h or
𝒩/ε. δ=1 or ε respectively. s^i majorizes the source up to K. -/
structure ScalarStep (K s r δ : ℝ) (c b : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ b i
  increment : ∀ i, |c (i+1) - c i| ≤ δ * K * (b i + s^i * |c i|)
  contract : ∀ i, b (i+1) ≤ r * b i + K * s^i * (|c i| + b i)

/-- e is the even remainder. b bounds the odd part as well. -/
structure Source (K s r : ℝ) (c b e : ℕ → ℝ) : Prop extends ScalarStep K s r 1 c b where
  even_nonneg : ∀ i, 0 ≤ e i
  even_le : ∀ i, e i ≤ b i
  parity : ∀ i, |c (i+1) - c i| ≤ K * (e i + s^i * b i + (s^i)^2 * |c i|)
  project : ∀ i, e (i+1) ≤ r*s * e i + K * (s^i * b i + (s^i)^2 * |c i|)

/-- A joined input at time i, propagated to a zero-field terminal evaluation.
Only local estimates are imposed. A nonprojectable cover uses the large-set gain. -/
def Joined (K s r : ℝ) (i n : ℕ) (even total value : ℝ) : Prop :=
  ∃ c b e : ℕ → ℝ, Source K s r c b e ∧ c 0 = 0 ∧
    (∀ k, |c (k+1) - c k| ≤ K * (e k + s^(i+k) * (b k + |c k|))) ∧
    (∀ k, e (k+1) ≤ r * e k + K * s^(i+k) * (b k + |c k|)) ∧
    b 0 ≤ total ∧ e 0 ≤ even ∧ |value - c n| ≤ e n

/-- Normalized connected numerator before the next step. The scalar
multiple of the denominator cancels from the difference. -/
structure PairRun (K s r L R : ℝ) (odd : Bool) (m : ℕ)
    (c b e v : ℕ → ℝ) (response : ℝ) where
  sep : ℕ → Prop
  persists : ∀ i, ¬sep i → ¬sep (i+1)
  u : ℕ → ℝ
  pair : ℕ → ℝ
  single : ℕ → ℝ
  vacuum : ℕ → ℝ
  denom : ℝ
  lower : 1 ≤ K * |denom|
  absent : ∀ i, ¬sep i → pair i = 0
  repr : ∀ i, u i = c i * single i + pair i - denom * vacuum i
  shift : Joined K s r 0 m (K * v 0 * reach L R 0) (K * v 0 * reach L R 0)
    (denom * response - u 0)
  local_join : ∀ i < m,
    let d := |c (i+1) - c i|
    let same := d + e i + s^i * b i + (s^i)^2 * |c i|
    let cross := b i + s^i * |c i|
    let w := K * v i * reach L R i
    Joined K s r (i+1) (m-(i+1)) (w * (if odd then cross else same))
      (w * (same + cross)) (u i - u (i+1))
  terminal : |u m| ≤ K * v m * reach L R m * e m

/-- Coordinates modulo the unit in the last two rows of Lemma 3.3.
X carries a fixed large multiple of 𝒩. a=L^(-Δ), d is the remainder
budget after the one-step error. h bounds the W column error. -/
structure OneStep (T : ℕ → Module.End ℝ (ℝ × X)) (a d h : ℝ) : Prop where
  coeff : ∀ i v, |(T i v).1 - a * v.1| ≤ a/8 * ‖v.2‖
  rest : ∀ i v, ‖(T i v).2‖ ≤ h * |v.1| + d * ‖v.2‖

/-- Centered, reflection-invariant, even coordinates. -/
structure TwoStep (T : ℕ → Module.End ℝ (ℝ × ℝ × X)) (a b d h : ℝ) : Prop where
  quad : ∀ i v, |(T i v).1 - a * v.1| ≤ a/8 * ‖v.2.2‖
  quart : ∀ i v, |(T i v).2.1 - b * v.2.1| ≤ b/8 * ‖v.2.2‖
  rest : ∀ i v, ‖(T i v).2.2‖ ≤ h * (|v.1| + |v.2.1|) + d * ‖v.2.2‖

/-- First-order responses at fixed m, positions measured in physical units. -/
structure WickProbe (ε C δ : ℝ) (H : ℕ → R3 → ℝ) (W : ℕ → ℕ → R3 → ℝ) : Prop where
  first : ∀ N x, |W 1 N x - H N x| ≤ C * ε^(1/4:ℝ) * Real.exp (-‖x‖/C)
  second : ∀ N x, |W 2 N x - H N x ^ 2| ≤ C * ε^(1/4:ℝ) * Real.exp (-‖x‖/C)
  fourth : ∀ N x, |W 4 N x - (H N x ^ 4 - 6 * δ * H N x ^ 2)| ≤
    C * ε^(1/4:ℝ) * Real.exp (-‖x‖/C)

/-- §6.1. The two terminal derivatives are subtracted at finite volume.
The three costs correspond to zero, one or two derivatives on the mark. -/
structure Cut (L Δ : ℝ) (σ : R3 → ℝ) (f : 𝓢(R3, ℝ)) (kernel : R3 → ℝ)
    (W : ℕ → ℕ → ℝ) (T V : ℕ → ℕ → R3 → ℝ) where
  uv : ℕ → ℕ → ℝ
  ir : ℕ → ℕ → ℝ
  jetDiff : ℕ → ℕ → ℕ → ℝ
  identity : ∀ N m, W N m = (∫ x, σ x * T N m x) + uv N m + ir N m
  upper : ∀ N m, uv N m =
    ∫ x, ∫ y, (σ x + σ y)/2 * kernel (L^N • (x-y)) * f x *
      ((1/2:ℝ) * (L^N)^(2*Δ) * f y - (L^N)^(Δ+3) * V N m y)
  lower : ∀ N m, Tendsto (fun q => -(jetDiff N m q) / 2) atTop (𝓝 (ir N m))

structure Infrared (K s r L : ℝ) (I : ℕ → ℕ → ℝ) : Prop where
  cost : ∀ N, ∃ c b e : ℕ → ℝ, Source K s r c b e ∧ |c 0| + b 0 ≤ K ∧
    ∀ m, |I N m| ≤ K * L^m * ((s^m)^2 + s^m * b m + e m)

/-- The tangent is in box coordinates, mass first. J is the integrated
connected insertion. mark is the response of one differentiated block. -/
structure Bulk (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ε ρ err : ℝ) (J : ℕ → ℕ → 𝓢(R3, ℝ) → ℝ) where
  T : ℕ → Module.End ℝ (ℝ × V)
  init : ℝ × V
  lam : ℕ → ℝ
  hyp : Dichotomy.Hyp T lam (1-ε) err ρ
  mark : ℕ → ℕ → 𝓢(R3, ℝ) → (Fin 3 → ℤ) → (ℝ × V) →ₗ[ℝ] ℝ
  sum : ∀ N m (f : 𝓢(R3, ℝ)), HasCompactSupport f →
    HasSum (fun z => mark N m f z (Dichotomy.it T N init)) (J N m f)
  majorant : ∀ m (f : 𝓢(R3, ℝ)), HasCompactSupport f → ∃ w : (Fin 3 → ℤ) → ℝ, Summable w ∧
    ∀ N z v, |mark N m f z v| ≤ w z * ‖v‖

/-- Normalized mixed exponential moments, in the order used by ward_of_decay. -/
def Moments (ν : Measure (Field R3)) (f g : 𝓢(R3, ℝ)) (W : ℕ → ℕ → ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ N, Tendsto (W N) atTop (𝓝 (w N))) ∧
    Tendsto w atTop (𝓝 ((∫ φ, φ g * Real.exp (φ f) ∂ν) / ∫ φ, Real.exp (φ f) ∂ν))

end ConformalPhi4.Abstract
