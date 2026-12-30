import ConformalPhi4.Limit.ResponseFields

/-! 分离显式源项和局部项。空间截断的大小只影响已经相减的局部项。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

variable {D : DCutoff} {Δ Λ a s g μ : ℝ} {f : Test} {V : E3 → ℝ} {n m L : ℕ}
  {γ : ℕ → Measure Sm}

lemma bare_cs (Δ : ℝ) (hl : 0 < Λ) (hf : HasCompactSupport f) :
    HasCompactSupport (bareSource Λ Δ f) :=
  HasCompactSupport.mul_left (f := fun _ => Λ⁻¹^(3-Δ))
    ((raw_compact hf).comp_homeomorph (Homeomorph.smulOfNeZero Λ⁻¹ (inv_ne_zero hl.ne')))

lemma source_upper (D : DCutoff) (Δ : ℝ) (hl : 0 < Λ) (α : ℝ) (b : R3)
    (hf : HasCompactSupport f) (hv : LocallyBoundedField V) :
    sourceTerm (bareSource Λ Δ f) V (endKernel D Δ Λ 1 (coeff α b)) =
      bareUpper D Δ Λ (coeff α b) f V := by
  have hj : Continuous (bareSource Λ Δ f) := sm_cont (bareTest Λ Δ f)
  have hi := end_integrable D Δ Λ zero_lt_one α b hj (bare_cs Δ hl hf) hv
  rw [endKernel_one] at hi ⊢
  exact integral_prod _ hi

lemma diagonal_lower (D : DCutoff) (hd : 1 ≤ 2*Δ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    Δ * (D.P Δ 0 1 0 - D.P Δ s 1 0) = 1/2 * (s^(2*Δ) * D.u 0) := by
  have h := euler_shell D hd hs ht 0
  rw [Ward1.eul,← Ward1.dir_eq,map_zero,add_zero,D.shell_value hd hs ht,map_zero,smul_zero] at h
  change 2*Δ*D.P Δ s 1 0 = D.u 0 - s^(2*Δ)*D.u 0 at h
  linarith only [h,wick_diagonal D hd]

def lowerSource (D : DCutoff) (Δ Λ s : ℝ) (α : ℝ) (b : R3) (f : Test) (V : E3 → ℝ) :=
  sourceTerm (bareSource Λ Δ f) V (endKernel D Δ Λ s (coeff α b))

def windowLocal (D : DCutoff) (hd : 1 ≤ 2*Δ) (hs : 0 ≤ s) (Λ : ℝ)
    (ha : 0 < a) (α : ℝ) (b : R3) (r : ResponseFields) :=
  localPart r (1/2*(s^(2*Δ)*D.u 0)) (sigma ha α (Λ⁻¹ • b))
    (windowK D hd hs ha α (Λ⁻¹ • b))

lemma local_window_sub (hd : 1 ≤ 2*Δ) (hL : 1 ≤ L)
    (law : ∀ q, D.Gaussian Δ L (n+m) q (γ q)) (hf : HasCompactSupport f)
    (h : DegreeSix γ (weightAt D Δ g μ L n m f))
    (h₀ : DegreeSix γ (weightAt D Δ g μ L n m 0))
    (ha : 0 < a) (α : ℝ) (b : R3) (hu : ∀ x, bareSource ((L:ℝ)^n) Δ f x ≠ 0 →
      ‖euclid x‖ + 2*(lowerScale L n m)⁻¹ ≤ a/8) :
    let r := actual D Δ g μ L n m γ f
    let Λ := (L:ℝ)^n
    localWindow D hd hL n m γ g μ ha α b f - localWindow D hd hL n m γ g μ ha α b 0 =
      windowLocal D hd (lowerScale_pos hL n m).le Λ ha α b r +
      bareUpper D Δ Λ (coeff α b) f r.V - lowerSource D Δ Λ (lowerScale L n m) α b f r.V := by
  intro r Λ
  have hp (q) := (law q).1
  have hl : 0 < Λ := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  have hw := weightAt_meas D Δ g μ hL n m hf
  have hw₀ := weightAt_meas D Δ g μ hL n m (f := 0) HasCompactSupport.zero
  have hv : LocallyBoundedField r.V := (fields_regular h h₀ hw hw₀ Δ g μ (D.P Δ 0 1 0)).odd
  have hs := lowerScale_pos hL n m
  have ht := lowerScale_le hL n m
  have hj : Continuous (bareSource Λ Δ f) := sm_cont (bareTest Λ Δ f)
  have hσ := (truncated_vf ha α (Λ⁻¹ • b)).bcσ.integrable
  have hx := local_sub h h₀ hw hw₀ Δ g μ (D.P Δ 0 1 0) (D.P Δ (lowerScale L n m) 1 0)
    hj hσ (window_cont hd hs ha α (Λ⁻¹ • b) D) (window_compact hd hs ht ha α (Λ⁻¹ • b) D)
  simp only [localWindow,bare_empty]
  refine hx.trans ?_
  change localPart r (Δ * (D.P Δ 0 1 0 - D.P Δ (lowerScale L n m) 1 0)) _ _ +
    sourceTerm (bareSource Λ Δ f) r.V _ = _
  rw [diagonal_lower D hd hs.le ht,source_split hd hs ht ha α b D hj (bare_cs Δ hl hf) hv hu,
    source_upper D Δ hl α b hf hv,← add_sub_assoc]
  rfl

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {ε : ℝ}
  {A : D.Dynamics P ε}

def WindowEquation (A : D.Dynamics P ε) (n m : ℕ) (f : Test) (r : ResponseFields)
    (ν : Law) (α : ℝ) (b : R3) :=
  let Δ := BMS.scalingDimension ε
  let Λ := (P.L:ℝ)^n
  ∀ᶠ a : ℝ in atTop, ∀ ha : 0 < a,
    response ν f (direction Δ α b f) =
      windowLocal D (dim_lower A) (lowerScale_pos P.odd.pos n m).le Λ ha α b r +
        bareUpper D Δ Λ (coeff α b) f r.V -
        lowerSource D Δ Λ (lowerScale P.L n m) α b f r.V

theorem Input.separated (h : Input D P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q)) →
    ∀ (u : ℕ → Law), (∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q)) →
    ∀ ν : Law, IsProbabilityMeasure ν → WeakLim u atTop ν →
    ∀ f : Test, HasCompactSupport f →
      let r := actual D (BMS.scalingDimension ε) g μ P.L n m γ f
      RegularFields r ∧ ∀ α b, WindowEquation A n m f r ν α b := by
  filter_upwards [h.window_identity,h.degreeSix] with ε hi hd
  intro A g μ hc hg n m γ law u hu ν hp hw f hf r
  have hγ (q) := (law q).1
  have h₁ := hd A g μ hc hg n m γ law f hf
  have h₂ := hd A g μ hc hg n m γ law 0 HasCompactSupport.zero
  let Δ := BMS.scalingDimension ε
  let Λ := (P.L:ℝ)^n
  refine ⟨fields_regular h₁ h₂ (weightAt_meas _ _ _ _ P.odd.pos n m hf)
    (weightAt_meas _ _ _ _ P.odd.pos n m (f := 0) HasCompactSupport.zero) ..,?_⟩
  intro α b
  have hl : 0 < Λ := pow_pos (zero_lt_one.trans P.L1) _
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall (0:R3)
  obtain ⟨B,hB⟩ := (bare_cs Δ hl hf).isBounded.subset_closedBall (0:E3)
  filter_upwards [eventually_ge_atTop (8 * (Λ*R)),
    eventually_ge_atTop (8*(2*B+2*(lowerScale P.L n m)⁻¹))] with a ha hb
  intro hpos
  refine (hi _ _ _ hc hg n m γ law u hu ν hp hw f hf α b a hpos ?_).trans
    (local_window_sub (dim_lower A) P.odd.pos law hf h₁ h₂ hpos α b ?_)
  · intro x hx
    have hu := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right] at hu
    exact (mul_le_mul_of_nonneg_left hu hl.le).trans (by linarith)
  intro x hx
  have hu := Metric.mem_closedBall.mp (hB (subset_tsupport (bareSource Λ Δ f) hx))
  rw [dist_zero_right] at hu
  linarith [euclid_bound x]

end
end ConformalPhi4.Limit
