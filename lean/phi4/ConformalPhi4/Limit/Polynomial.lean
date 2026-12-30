import ConformalPhi4.Limit.PointBounds

/-! 有限体积的局部多项式观测量，及其逐点极限和一致上界。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (v1 v2 NN)

def atPair (F : ℝ → ℝ → ℝ) (x y : E3) (φ : Sm) := F ((φ : E3 → ℝ) x) ((φ : E3 → ℝ) y)

def PairLimit (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ q x y, Integrable (fun φ => W q φ * atPair F x y φ) (γ q)) ∧
  (∃ B, ∀ q x y, |sample γ W (atPair F x y) q| ≤ B) ∧
  ∀ x y, ∃ a, Tendsto (sample γ W (atPair F x y)) atTop (𝓝 a)

variable {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ} {F G : ℝ → ℝ → ℝ}

lemma PairLimit.tendsto (h : PairLimit γ W F) (x y : E3) :
    Tendsto (sample γ W (atPair F x y)) atTop (𝓝 (localLimit γ W (atPair F x y))) := by
  obtain ⟨a,ha⟩ := h.2.2 x y
  rw [localLimit,ha.limUnder_eq]; exact ha

lemma PairLimit.add (h : PairLimit γ W F) (h' : PairLimit γ W G) :
    PairLimit γ W (fun t s => F t s + G t s) := by
  let U := fun t s => F t s + G t s
  have e (x y q) : sample γ W (atPair U x y) q =
      sample γ W (atPair F x y) q + sample γ W (atPair G x y) q := by
    simp only [sample,avg,atPair,U,mul_add]
    rw [← add_div]; exact congrArg (· / (∫ φ, W q φ ∂γ q)) (integral_add (h.1 q x y) (h'.1 q x y))
  obtain ⟨B,hB⟩ := h.2.1
  obtain ⟨C,hC⟩ := h'.2.1
  refine ⟨fun q x y => ?_,⟨B+C,fun q x y => ?_⟩,fun x y => ?_⟩
  · simp only [atPair,mul_add]
    exact (h.1 q x y).add (h'.1 q x y)
  · rw [e]
    exact (abs_add_le ..).trans (add_le_add (hB ..) (hC ..))
  exact ⟨_,((h.tendsto x y).add (h'.tendsto x y)).congr fun q => (e x y q).symm⟩

lemma PairLimit.mul (h : PairLimit γ W F) (a : ℝ) :
    PairLimit γ W (fun t s => a * F t s) := by
  let U := fun t s => a * F t s
  have e (x y q) : sample γ W (atPair U x y) q = a * sample γ W (atPair F x y) q := by
    simp only [sample,avg,atPair,U,mul_left_comm (W q _) a,integral_const_mul,mul_div_assoc]
  obtain ⟨B,hB⟩ := h.2.1
  refine ⟨fun q x y => ?_,⟨|a| * B,fun q x y => ?_⟩,fun x y => ?_⟩
  · simp only [atPair,mul_left_comm (W q _) a]
    exact (h.1 q x y).const_mul a
  · rw [e,abs_mul]
    exact mul_le_mul_of_nonneg_left (hB ..) (abs_nonneg _)
  exact ⟨_,((h.tendsto x y).const_mul a).congr fun q => (e x y q).symm⟩

def DegreeSix (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) :=
  ∀ (j k : ℕ), j+k ≤ 6 → PairLimit γ W (fun x y => x^j * y^k)

lemma DegreeSix.first (h : DegreeSix γ W) (g μ c : ℝ) :
    PairLimit γ W (fun x _ => v1 g μ c x) := by
  have hp := ((h 3 0 (by decide)).mul (4*g)).add ((h 1 0 (by decide)).mul (2*μ-12*g*c))
  convert! hp using 1
  funext x y; unfold v1; ring

lemma DegreeSix.second (h : DegreeSix γ W) (g μ c : ℝ) :
    PairLimit γ W (fun x _ => v2 g μ c x) := by
  have hp := ((h 2 0 (by decide)).mul (12*g)).add ((h 0 0 (by decide)).mul (2*μ-12*g*c))
  convert! hp using 1
  funext x y; unfold v2; ring

lemma DegreeSix.transport (h : DegreeSix γ W) (Δ g μ c : ℝ) :
    PairLimit γ W (fun x _ => NN Δ g μ c x) := by
  let a := (4*Δ-3)*g
  let b := (2*Δ-3)*μ
  have hp := (((h 4 0 (by decide)).mul a).add ((h 2 0 (by decide)).mul (b-6*c*a))).add
    ((h 0 0 (by decide)).mul (3*c^2*a-c*b))
  convert! hp using 1
  funext x y; unfold NN a b; ring

lemma DegreeSix.pair (h : DegreeSix γ W) (g μ c : ℝ) :
    PairLimit γ W (fun x y => v1 g μ c x * v1 g μ c y) := by
  let a := 4*g
  let b := 2*μ-12*g*c
  have hp := (((h 3 3 (by decide)).mul (a*a)).add
    (((h 3 1 (by decide)).add (h 1 3 (by decide))).mul (a*b))).add ((h 1 1 (by decide)).mul (b*b))
  convert! hp using 1
  funext x y; unfold v1 a b; ring

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}

theorem Input.degreeSix (h : Input D P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
      ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q)) →
      ∀ f : Test, HasCompactSupport f → DegreeSix γ (weightAt D (BMS.scalingDimension ε) g μ P.L n m f) := by
  filter_upwards [h.powerLimits,h.single] with ε hp hs
  intro A g μ hc hg n m γ law f hf
  have hl := hp A g μ hc hg n m γ law
  obtain ⟨B,hB⟩ := powers_bound hs hc hg law (hl 0 HasCompactSupport.zero) hf
  intro j k hj
  exact ⟨fun q x y => powers_int P.odd.pos (dim_lower A) hg (law q) hf μ j k x y,
    ⟨B,fun q x y => hB q j k hj x y⟩,fun x y => ⟨_,hl f hf j k (by omega) x y⟩⟩

end
end ConformalPhi4.Limit
