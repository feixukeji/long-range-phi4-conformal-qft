import ConformalQFT.RadialGapError

/-! The two signed random variables defining the channels. Their laws
at the different times are related by the dilation of the field. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Abstract (lap HasExp scale)
open Mark (Channel reflTest)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ν : Law} {n r : ℕ} {u : Fin r → Test} {v : Fin n → Test} {f : Test}

def mirrorTests (i : Fin 3) (u : Fin r → Test) : Fin r → Test := fun a => reflTest i (u a)

lemma Compact.mirror (hu : Compact u) (i : Fin 3) : Compact (mirrorTests i u) :=
  fun a => Point.pull_cs _ (hu a)

lemma mirror_scaled (Δ t : ℝ) (u : Fin r → Test) (i : Fin 3) :
    mirrorTests i (scaledTests Δ t u) = scaledTests Δ t (mirrorTests i u) := by
  funext j
  ext x
  simp only [mirrorTests,scaledTests,reflTest,Point.pull_apply,Abstract.scale_apply,map_smul]

def signed (c : Channel) (ν : Law) (u : Fin r → Test) : Config → ℝ :=
  match c with
  | .scalar => fun φ => poly u φ - ∫ ψ, poly u ψ ∂ν
  | .spin j _ => (poly u - poly (mirrorTests 0 u)) -
      (poly (mirrorTests j u) - poly (mirrorTests 0 (mirrorTests j u)))

lemma signed_continuous (c : Channel) (ν : Law) (u : Fin r → Test) :
    Continuous (signed c ν u) := by
  cases c with
  | scalar => exact (continuous_poly _).sub continuous_const
  | spin =>
    exact ((continuous_poly _).sub (continuous_poly _)).sub
      ((continuous_poly _).sub (continuous_poly _))

lemma square_int (he : HasExp ν) (hu : Compact u) :
    Integrable (fun φ => poly u φ ^ 2) ν := by
  have h := poly_int he (hu.append hu)
  exact h.congr (ae_of_all _ fun φ => (poly_append u u φ).trans (sq _).symm)

lemma signed_square [IsProbabilityMeasure ν] (he : HasExp ν) (hu : Compact u) (c : Channel) :
    Integrable (fun φ => signed c ν u φ ^ 2) ν := by
  have hh {f g : Config → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h₁ : Integrable (fun φ => f φ^2) ν) (h₂ : Integrable (fun φ => g φ^2) ν) :
      Integrable (fun φ => (f-g) φ ^ 2) ν :=
    ((h₁.add h₂).const_mul (2:ℝ)).mono' ((hf.sub hg).pow 2).aestronglyMeasurable
      (ae_of_all _ fun φ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simp only [Pi.sub_apply,Pi.add_apply]
        nlinarith [sq_nonneg (f φ+g φ)])
  cases c with
  | scalar =>
    exact hh (continuous_poly u)
      (continuous_const (y := ∫ φ, poly u φ ∂ν)) (square_int he hu) (integrable_const _)
  | spin j _ =>
    exact hh ((continuous_poly _).sub (continuous_poly _)) ((continuous_poly _).sub (continuous_poly _))
      (hh (continuous_poly _) (continuous_poly _) (square_int he hu) (square_int he (hu.mirror 0)))
      (hh (continuous_poly _) (continuous_poly _) (square_int he (hu.mirror j))
        (square_int he ((hu.mirror j).mirror 0)))

lemma invariant_integral {T : Test →L[ℝ] Test} (h : Point.Invariant ν T)
    {G : Config → ℝ} (hG : Continuous G) :
    (∫ φ, G (Point.act T φ) ∂ν) = ∫ φ, G φ ∂ν := by
  rw [← integral_map (Point.act_meas _).aemeasurable hG.aestronglyMeasurable]
  rw [show ν.map (Point.act T) = ν from h]

lemma mixed_mirror {i : Fin 3} (hi : Point.Invariant ν (reflTest i))
    (u : Fin r → Test) (f : Test) :
    mixed ν (mirrorTests i u) f = mixed ν u (reflTest i f) := by
  have he : reflTest i (reflTest i f) = f := by
    ext x
    simp only [reflTest,Point.pull_apply,Mark.reflect_twice]
  have h := invariant_integral hi (G := fun φ => poly u φ * Real.exp (φ (reflTest i f)))
    ((continuous_poly _).mul (FieldBorel.cont_ev _).rexp)
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  change poly (mirrorTests i u) φ * Real.exp (φ f) =
    poly (mirrorTests i u) φ * Real.exp (φ (reflTest i (reflTest i f)))
  rw [he]

lemma signed_exp (he : HasExp ν) (hi : ∀ i, Point.Invariant ν (reflTest i)) (hu : Compact u)
    (hf : HasCompactSupport f) (c : Channel) :
    (∫ φ, signed c ν u φ * Real.exp (φ f) ∂ν) = c.moment ν u f := by
  cases c with
  | scalar =>
    simp only [signed,sub_mul]
    rw [integral_sub (mixed_int he hu hf) ((he f hf).const_mul _),integral_const_mul]
    rfl
  | spin j hj =>
    have h₀ := mixed_int he hu hf
    have h₁ := mixed_int he (hu.mirror 0) hf
    have h₂ := mixed_int he (hu.mirror j) hf
    have h₃ := mixed_int he ((hu.mirror j).mirror 0) hf
    simp only [signed,Pi.sub_apply,sub_mul]
    erw [integral_sub (h₀.sub h₁) (h₂.sub h₃),integral_sub' h₀ h₁,integral_sub' h₂ h₃]
    change (mixed ν u f - mixed ν (mirrorTests 0 u) f) -
      (mixed ν (mirrorTests j u) f - mixed ν (mirrorTests 0 (mirrorTests j u)) f) = _
    rw [mixed_mirror (hi 0),mixed_mirror (hi j),mixed_mirror (hi 0),mixed_mirror (hi j),
      Mark.refl_comm j 0]
    rfl

lemma signed_scale {Δ t : ℝ} (hi : Point.Invariant ν (scale Δ (-t))) (c : Channel) (u : Fin r → Test)
    (φ : Config) : signed c ν (scaledTests Δ t u) φ = signed c ν u (Point.act (scale Δ (-t)) φ) := by
  cases c with
  | scalar =>
    have h : (∫ φ, poly (scaledTests Δ t u) φ ∂ν) = ∫ φ, poly u φ ∂ν :=
      invariant_integral hi (continuous_poly u)
    rw [signed,signed,h]
    rfl
  | spin =>
    simp only [signed,mirror_scaled]
    rfl

namespace Mark
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics
open Interpolation
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {δ K : ℝ}
local notation "Δ" => scalingDimension ε

def process (ν : Law) (δ τ : ℝ) (c : Channel) (u : Fin r → ConformalQFT.Test) (k : ℕ) :=
  signed c ν (scaledTests δ ((k+1:ℕ)*τ) u)

lemma process_square (d : Limit.PointCase F U ν) (u : Fin r → ConformalQFT.Test) (c : Channel) (k : ℕ) :
    (∫ φ, process ν Δ (Real.log P.L) c u k φ ^ 2 ∂ν) = ∫ φ, signed c ν u φ ^ 2 ∂ν := by
  have := d.data.moments.prob
  let t := ((k+1:ℕ):ℝ)*Real.log P.L
  have hi : Point.Invariant ν (Abstract.scale Δ (-t)) :=
    Point.Invariant.of_lap d.data.moments.exp fun f _ =>
      Point.lap_scale (d.ward d.blockIdentity).1 _ f
  change (∫ φ, signed c ν (scaledTests Δ t u) φ ^ 2 ∂ν) = _
  simp_rw [signed_scale hi]
  exact invariant_integral hi (G := fun φ => signed c ν u φ ^ 2) ((signed_continuous ..).pow 2)

end Mark
end
end ConformalQFT.Radial
