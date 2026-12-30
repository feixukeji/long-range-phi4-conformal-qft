import ConformalQFT.TwistPassBounds

/-! The square of the cubed envelope is integrable, uniformly in mesh
depth. Its three factors allow one source and a shifted marked activity. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5700

def Moments (κ α : ℝ) (μ : ℕ → Measure Sm) :=
  ∀ X : Finset Blk, (∀ x ∈ X, x.lev = 0) → ∀ n,
    Integrable (fun ζ => ‖weight κ α X ζ ^ 3‖^2) (μ n) ∧
    (∫ ζ, ‖weight κ α X ζ ^ 3‖^2 ∂μ n) ≤ 2^X.card

variable {κ α ε : ℝ} {X : Finset Blk} {P : Measure Sm} [IsProbabilityMeasure P]
    {μ : ℕ → Measure Sm} [∀ n, IsProbabilityMeasure (μ n)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
lemma Moments.comp (h : Moments κ α μ) (r : ℕ → ℕ) :
    Moments κ α (fun n => μ (r n)) := fun X hx n => h X hx (r n)

lemma Tame.average {f : ℕ → Sm → ℂ} {g : Sm → ℂ} (hf : Tame κ α X 3 f)
    (hw : PatchWeak μ P) (hm : Moments κ α μ) (hx : ∀ x ∈ X, x.lev = 0)
    (h : Moves f g) :
    Tendsto (fun n => ∫ ζ, f n ζ ∂μ n) atTop (𝓝 (∫ ζ, g ζ ∂P)) := by
  obtain ⟨M,_,hM⟩ := hf
  refine smooth_average (C := M^2 * 2^X.card) hw h ?_
  filter_upwards [hM] with i hi
  obtain ⟨hi₀,hb⟩ := hm X hx i
  have h₁ (ζ) : ‖f i ζ‖^2 ≤ M^2 * ‖weight κ α X ζ ^ 3‖^2 := by
    rw [Real.norm_eq_abs,sq_abs,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hi.2 ζ) _
  have h₂ := hi₀.const_mul (M^2)
  have h₃ : Integrable (fun ζ => ‖f i ζ‖^2) (μ i) :=
    h₂.mono' (hi.1.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h₁ ζ)
  refine ⟨hi.1,h₃,(integral_mono h₃ h₂ h₁).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

lemma weight_cube (κ : ℝ) (L : ℕ) (ε : ℝ) (X : Finset Blk) (ζ : Sm) :
    weight κ (fluctuationStrength L ε κ) X ζ ^ 3 =
      fluctReg (3*(3*κ)) (fluctuationStrength L ε (3*κ)) (restrict X ζ) := by
  simp only [weight,fluctReg,largeReg,mul_pow,← Real.exp_nat_mul,fluctuationStrength,
    Nat.cast_ofNat,mul_assoc]

theorem mesh_moments {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (he : ε ∈ Ioc (0:ℝ) (1/5))
    {L : ℕ} (hl : 1 < (L:ℝ)) (hk : κ ∈ Ioc 0 ((patch_cost hs hr hB hF hn).choose/64))
    (k : ℕ → ℕ) :
    Moments κ (fluctuationStrength L ε κ)
      (fun n => noise hs hn (power_interval he) hl.le (k n)) := by
  intro X hx n
  have h₀ : 3*κ ≤ 64*κ := by linarith [hk.1]
  have h := (patch_cost hs hr hB hF hn).choose_spec.2 (3*κ)
    ⟨by linarith [hk.1],h₀.trans ((le_div_iff₀' (by norm_num : (0:ℝ) < 64)).mp hk.2)⟩ hl he X hx (k n)
  have hc : Continuous (fun x : Patch X => ‖fluctReg (3*(3*κ)) (fluctuationStrength L ε (3*κ)) x‖^2) :=
    (fluct_continuous ..).norm.pow 2
  simp only [weight_cube]
  exact ⟨(patch_integrable hc).mp h.1,(patch_integral hc).symm.trans_le h.2.1⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
