import ConformalQFT.ShellPatch
import ConformalQFT.MeshAverage
import ConformalPhi4.WardProjectionTaylor

/-! Convergence of mesh expectations dominated by a common regulator.
The square bound is uniform on each fixed finite set, including a
disconnected union of occupied blocks. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ENNReal SchwartzMap FourierTransform Real
open private strength_eq from ConformalQFT.MeshAverage
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500

variable {ι : Type} {l : Filter ι} [l.NeBot] {X : Finset Blk}
    {L : ℕ} {κ α ε : ℝ} {P : Measure Sm} [IsProbabilityMeasure P]

def restrict (X : Finset Blk) := restrictSmooth 6 (by decide) X

lemma large_continuous (κ : ℝ) : Continuous (fun y : Patch X => largeReg κ y) :=
  (GaussianSquare.grad_continuous.const_mul κ).rexp

lemma fluct_continuous (κ α : ℝ) : Continuous (fun y : Patch X => fluctReg κ α y) :=
  (large_continuous κ).mul (GaussianSquare.mass_continuous.const_mul α).rexp

lemma patch_integral {𝕜 : Type} [RCLike 𝕜] {f : Patch X → 𝕜} (hf : Continuous f) :
    (∫ ζ, f ζ ∂(patchLaw X P : Measure (Patch X))) = ∫ ζ, f (restrict X ζ) ∂P :=
  integral_map (restrictSmooth_measurable _ _ _).aemeasurable hf.aestronglyMeasurable

lemma patch_integrable {f : Patch X → ℝ} (hf : Continuous f) :
    Integrable f (patchLaw X P : Measure (Patch X)) ↔ Integrable (fun ζ => f (restrict X ζ)) P :=
  integrable_map_measure hf.aestronglyMeasurable (restrictSmooth_measurable _ _ _).aemeasurable

lemma reg_square (κ α : ℝ) (x : Patch X) :
    ‖fluctReg κ α x‖^2 = fluctReg (2*κ) (2*α) x := by
  simp only [fluctReg,largeReg,Real.norm_eq_abs,sq_abs,mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [mul_assoc (2:ℝ) κ,mul_assoc (2:ℝ) α]

lemma large_square (κ : ℝ) (x : Patch X) : ‖largeReg κ x‖^2 = largeReg (2*κ) x := by
  simp only [largeReg,Real.norm_eq_abs,sq_abs,← Real.exp_nat_mul]
  push_cast
  rw [mul_assoc]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (hl : 1 < (L:ℝ))
    (hP : Shell.Gaussian (Shell.limitKernel F (power ε) (Ioc 1 L)) P)

include hr hB hF in
theorem patch_cost :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ {L : ℕ} (hl : 1 < (L:ℝ)) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) (1/5)), ∀ (X : Finset Blk), (∀ x ∈ X, x.lev = 0) →
    ∀ k : ℕ,
    let μ := noise hs hn (power_interval he) hl.le k
    let α := fluctuationStrength L ε κ
    let Q := (patchLaw X μ : Measure (Patch X))
    Integrable (fun x => ‖fluctReg (3*κ) α x‖^2) Q ∧
    (∫ x, ‖fluctReg (3*κ) α x‖^2 ∂Q) ≤ 2^X.card ∧
    Integrable (fun x => ‖largeReg κ x‖^2) Q ∧
    (∫ x, ‖largeReg κ x‖^2 ∂Q) ≤ 2^X.card := by
  obtain ⟨ν,hν,H⟩ := mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)
  refine ⟨ν/6,by positivity,?_⟩
  intro κ hk L hl ε he X hx k μ α Q
  have hp := hk.1
  have h₁ := H _ (power_interval he) L hl.le k 0 X hx (2*(3*κ))
    ⟨by positivity,by linarith [hk.2]⟩ (2*κ) ⟨by positivity,by linarith⟩ 0
  have h₂ := H _ (power_interval he) L hl.le k 0 X hx (2*κ)
    ⟨by positivity,by linarith [hk.2]⟩ κ ⟨hp,by linarith⟩ 0
  simp only [Q,reg_square,large_square,patch_integrable (fluct_continuous ..),
    patch_integral (fluct_continuous ..),patch_integrable (large_continuous ..),
    patch_integral (large_continuous ..),α,strength_eq,← mul_assoc (2:ℝ) κ]
  have hb := h₂.2.2.2.1
  have hi := h₂.1
  simp only [add_zero,Projection.zero_reg,mul_one] at hi hb
  exact ⟨h₁.2.1,h₁.2.2.2.2.1,hi,hb⟩

include hr hB hF hP in
theorem dominated_average {k : ι → ℕ} (ht : Tendsto k l atTop)
    {f : ι → Patch X → ℂ} {g : Patch X → ℂ} {R : Patch X → ℝ} {C M : ℝ}
    (hg : Continuous g) (hv : WeakAverage.Varies l f g)
    (hf : ∀ᶠ i in l, Continuous (f i) ∧ ∀ x, ‖f i x‖ ≤ M * R x)
    (hb : ∀ j, let Q := (patchLaw X (noise hs hn (power_interval he) hl.le j) : Measure (Patch X))
      Integrable (fun x => ‖R x‖^2) Q ∧ (∫ x, ‖R x‖^2 ∂Q) ≤ C) :
    Tendsto (fun i => ∫ ζ, f i (restrict X ζ) ∂noise hs hn (power_interval he) hl.le (k i)) l
      (𝓝 (∫ ζ, g (restrict X ζ) ∂P)) := by
  let Q (i) := patchLaw X (noise hs hn (power_interval he) hl.le (k i))
  have htight : IsTightMeasureSet (range fun i => (Q i : Measure (Patch X))) :=
    (patch_tight hs hr hB hF hn (power_interval he) hl.le X).subset
      (by rintro _ ⟨i,rfl⟩; exact ⟨k i,rfl⟩)
  have hw : Tendsto Q l (𝓝 (patchLaw X P)) :=
    (patch_identify hs hr hB hF hn (power_interval he) hl hP X).comp ht
  have hfi : ∀ᶠ i in l, Measurable (f i) ∧ Integrable (fun x => ‖f i x‖^2)
      (Q i : Measure (Patch X)) ∧ (∫ x, ‖f i x‖^2 ∂(Q i : Measure (Patch X))) ≤ M^2*C := by
    filter_upwards [hf] with i hi
    obtain ⟨h₀,h₁⟩ := hb (k i)
    have h (x) : ‖f i x‖^2 ≤ M^2 * ‖R x‖^2 := by
      rw [Real.norm_eq_abs,sq_abs,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hi.2 x) _
    have h₂ := h₀.const_mul (M^2)
    have h₃ : Integrable (fun x => ‖f i x‖^2) (Q i : Measure (Patch X)) :=
      h₂.mono' (hi.1.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h x)
    refine ⟨hi.1.measurable,h₃,(integral_mono h₃ h₂ h).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  rw [← patch_integral hg]
  exact (WeakAverage.integral htight hw hg hv hfi).congr' (hf.mono fun i hi => patch_integral hi.1)

end
end ConformalQFT.Lattice.Mesh
