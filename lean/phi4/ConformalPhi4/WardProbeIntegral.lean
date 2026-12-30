import ConformalPhi4.WardProbeInteraction

/-! The translated Gaussian integral of each pure insertion,
with one uniform error for all four coefficients. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open Wick FluctuationLaw
variable (hx : Δ₀ ∈ X) (p : Option Power)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open Joint

lemma integral_compare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {u v : Ω → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable Z μ) (h₀ : ∀ t, ‖v t‖ ≤ d*Z t)
    (h₁ : ∀ t, ‖u t - v t‖ ≤ a*Z t) :
    ‖(∫ t, u t ∂μ) - ∫ t, v t ∂μ‖ ≤ a * ∫ t, Z t ∂μ := by
  have hv' := (hi.const_mul d).mono' hv.aestronglyMeasurable (Eventually.of_forall h₀)
  have h := (hi.const_mul a).mono' (hu.sub hv).aestronglyMeasurable (Eventually.of_forall h₁)
  have hu' : Integrable u μ := by
    have e : (fun i => u i - v i) + v = u := by ext; simp
    exact e ▸ h.add hv'
  rw [← integral_sub hu' hv',← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall h₁)

lemma scalar_meas (A : D.Dynamics P ε) (n : ℕ) (f : Test) :
    Measurable (scalarAt A f n p) := by
  have h := (ev_meas_at 0).add_const ((offset A n f : E3 → ℝ) 0)
  have hm : Measurable (probeScalar p ((A.J.D.C:E3 → ℝ) 0)) := by
    change Measurable (fun t => probeScalar p ((A.J.D.C:E3 → ℝ) 0) t)
    rcases p with _|(_|_|_) <;> simp only [probeScalar,Power.poly,wick2,wick4] <;> fun_prop
  exact hm.comp h

include F hX hx in
lemma bare_meas (n : ℕ) (f : Test) :
    Measurable (fun ζ => F.bareProbe X n p X (shifted A X n f ζ)) := by
  have h := strip_probe (F := F) hX hx p n
  have h' := h.full.sub h.error
  rw [sub_sub_cancel] at h'
  obtain ⟨k,hk⟩ := h'.mark.2.2 X
  simp only [← hk]
  exact k.shift_measurable _

def prediction (A : D.Dynamics P ε) (f : Test) (n : ℕ) (p : Option Power) :=
  probeScalar p (missing A) (probeMean A f n 0)

lemma predicted (A : D.Dynamics P ε) (f : Test) (n : ℕ) (hj : Ward1.BC (f ∘ euclid)) :
    (∫ ζ, (Source.factor A.J.M.P (smearSource (f ∘ euclid)) 1 ζ : ℂ) *
      (scalarAt A f n p ζ : ℂ) ∂A.J.M.P) = (prediction A f n p:ℂ) := by
  have := A.J.M.probability
  simp only [← Complex.ofReal_mul,integral_complex_ofReal]
  apply congrArg Complex.ofReal
  cases p with
  | none =>
    obtain ⟨hg,h₀,_⟩ := A.J.M.smearSource_gaussian hj
    simp only [scalarAt,probeScalar,mul_one,prediction]
    exact (Source.factor_mean hg h₀ 1).2
  | some j =>
    refine (A.J.M.tilted_wick (L := P.L) (ε := ε) hj 0 j ((offset A n f : E3 → ℝ) 0)).trans ?_
    exact congrArg₂ j.poly (missing_eq A) ((mean_shift A f n 0).trans
      (congrArg (probeMean A f n) (map_zero euclid)))

def densityPrice (D : DCutoff) (U : PairPlan P) (T M : ℝ) (k : ℕ) :=
  fieldPrice P k * momentPrice D U M * (factorCost N.K₁ T * 2^k)

include G hx hX hf in
theorem Context.integral_error (n : ℕ)
    (hj : Located X (f ∘ euclid)) (hm : mass (f ∘ euclid) ≤ T) :
    ‖tiltedIntegral A (f ∘ euclid) X (translate A (offset A n f) (F.bareProbe X n p)) -
      (prediction A f n p : ℂ)‖ ≤ densityPrice D U T M X.card * ε := by
  let l := Source.factor A.J.M.P (smearSource (f ∘ euclid)) 1
  have hl : Measurable l := (factor_noise A.J.M hj.1 hm).meas
  have hL := Complex.measurable_ofReal.comp hl
  have h₁ := hL.mul (bare_meas (F := F) hX hx p n f)
  have h₂ := hL.mul (Complex.measurable_ofReal.comp (scalar_meas p A n f))
  obtain ⟨hi,hb⟩ := G.density_moment hj hm hX
  have he := A.S.small.range.1
  have hc := fieldPrice_nn P X.card
  have hq := momentPrice_pos D U M
  rw [← predicted p A f n hj.1]
  refine (integral_compare (d := 10*momentPrice D U M)
    (a := fieldPrice P X.card * ε * momentPrice D U M) h₁ h₂ hi ?_ ?_).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by unfold densityPrice; ring))
  · intro ζ
    have hh := G.eighth hX M ζ
    have hs := (poly_radius hf A n X ζ).1
    simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((scalar_at_bound hf hx p A n ζ).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hs (by decide : 4 ≤ (8:ℕ))).trans hh)
        (by norm_num))) (abs_nonneg _)).trans_eq ?_
    unfold l; ring
  intro ζ
  simp only [Pi.mul_apply,Function.comp_apply,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((interaction_point (F := F) hX hf hx p n ζ).trans
    (mul_le_mul_of_nonneg_left (G.eighth hX M ζ) (by positivity))) (abs_nonneg _)).trans_eq ?_
  unfold l; ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
