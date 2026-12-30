import ConformalPhi4.Limit.LocalRhs

/-! 命题 6.1 中先相减再去体积的局部等式。选定空间窗，所有积分都在欧氏空间上。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
variable {D : DCutoff} {Δ g μ a : ℝ} {L n m : ℕ} {f : Test}
  {γ : ℕ → Measure Sm} {ν : Law}

def lowerScale (L n m : ℕ) := ((L:ℝ)^(n+m))⁻¹

lemma lowerScale_pos (hL : 1 ≤ L) (n m : ℕ) : 0 < lowerScale L n m := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  unfold lowerScale; positivity

lemma lowerScale_le (hL : 1 ≤ L) (n m : ℕ) : lowerScale L n m ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))

def localWindow (D : DCutoff) (hd : 1 ≤ 2*Δ) (hL : 1 ≤ L) (n m : ℕ)
    (γ : ℕ → Measure Sm) (g μ : ℝ) (ha : 0 < a) (α : ℝ) (b : R3) (f : Test) :=
  let Λ := (L:ℝ)^n
  localRhs γ (weightAt D Δ g μ L n m f) Δ g μ (D.P Δ 0 1 0) (D.P Δ (lowerScale L n m) 1 0)
    (sigma ha α (Λ⁻¹ • b)) (bareSource Λ Δ f)
    (windowK D hd (lowerScale_pos hL n m).le ha α (Λ⁻¹ • b))

theorem window_rhs_limit (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian Δ L (n+m) q (γ q)) (hf : HasCompactSupport f)
    (h : DegreeSix γ (weightAt D Δ g μ L n m f))
    (ha : 0 < a) (α : ℝ) (b : R3) :
    Tendsto (fun q => windowRhs D hd hL (n+m) q (γ q) g μ ha α (((L:ℝ)^n)⁻¹ • b)
      (bareSource ((L:ℝ)^n) Δ f)) atTop (𝓝 (localWindow D hd hL n m γ g μ ha α b f)) :=
  local_rhs_limit hL hd hg law hf h _ _ (truncated_vf ha α _).bcσ
    (window_cont hd (lowerScale_pos hL n m) ha α _ D)
    (window_compact hd (lowerScale_pos hL n m) (lowerScale_le hL n m) ha α _ D)

lemma bare_empty (Λ Δ : ℝ) : bareSource Λ Δ 0 = 0 := by
  funext x; simp [bareSource,nextSource]

theorem window_sub_limit (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian Δ L (n+m) q (γ q)) (hf : HasCompactSupport f)
    (h : DegreeSix γ (weightAt D Δ g μ L n m f))
    (h₀ : DegreeSix γ (weightAt D Δ g μ L n m 0))
    (ha : 0 < a) (α : ℝ) (b : R3) :
    Tendsto (fun q => windowDifference D hd hL n m q (γ q) g μ ha α b f)
      atTop (𝓝 (localWindow D hd hL n m γ g μ ha α b f -
        localWindow D hd hL n m γ g μ ha α b 0)) := by
  have hz := window_rhs_limit hL hd hg law (f := 0) HasCompactSupport.zero h₀ ha α b
  simp only [bare_empty] at hz
  exact (window_rhs_limit hL hd hg law hf h ha α b).sub hz

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {ε : ℝ}
  {A : D.Dynamics P ε}

theorem Input.window_identity (h : Input D P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q)) →
    ∀ (u : ℕ → Law), (∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q)) →
    ∀ ν : Law, IsProbabilityMeasure ν → WeakLim u atTop ν →
    ∀ f : Test, HasCompactSupport f → ∀ (α : ℝ) (b : R3) (a : ℝ) (ha : 0 < a),
      (∀ x ∈ tsupport f, (P.L:ℝ)^n * ‖x‖ ≤ a/8) →
      response ν f (direction (BMS.scalingDimension ε) α b f) =
        localWindow D (dim_lower A) P.odd.pos n m γ g μ ha α b f -
        localWindow D (dim_lower A) P.odd.pos n m γ g μ ha α b 0 := by
  filter_upwards [h.single,h.degreeSix] with ε hs hd
  intro A g μ hc hg n m γ law u hu ν hp hw f hf α b a ha ht
  have h' := hd A g μ hc hg n m γ law
  exact tendsto_nhds_unique
    (window_volume hs hc hg hu hw law hf ha ht (direction_apply _ α b hf))
    (window_sub_limit P.odd.pos (dim_lower A) hg law hf (h' _ hf)
      (h' 0 HasCompactSupport.zero) ha α b)

end
end ConformalPhi4.Limit
