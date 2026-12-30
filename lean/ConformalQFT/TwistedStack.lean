import ConformalQFT.TwistedOrbit
import ConformalQFT.TwistEnd
import ConformalQFT.MeshInteraction

/-! Successive integrations of signed smooth fields have exactly the
shifted-grid Gaussian law at the original lattice sites. The depth is
kept separate from the total number of sites. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Classical
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {ε : ℝ} {N L q : ℕ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hN : Odd N) (ho : Odd L)

def sample (N L k : ℕ) (ε : ℝ) (φ : Sm) : Vector N :=
  ((L:ℝ)^k)^(-scalingDimension ε) •
    WithLp.toLp 2 (fun i : Box N => DCutoff.eval φ (siteAt L k i.val))

lemma sample_meas (N L k : ℕ) (ε : ℝ) : Measurable (sample N L k ε) := by
  unfold sample
  exact ((WithLp.measurable_toLp 2 _).comp
    (measurable_pi_lambda _ fun i : Box N => ev_meas_at (siteAt L k i.val).ofLp)).const_smul
      (((L:ℝ)^k)^(-scalingDimension ε))

def mix (L : ℕ) (ε : ℝ) (p : Sm × Sm) := Volume.down L ε p.2 + p.1

lemma mix_meas (L : ℕ) (ε : ℝ) : Measurable (mix L ε) :=
  ((scl_meas _ _).comp measurable_snd).add measurable_fst

include ho in
lemma sample_mix (N k : ℕ) (ε : ℝ) (p : Sm × Sm) :
    sample N L k ε (mix L ε p) = sample N L k ε p.1 + sample N L (k+1) ε p.2 := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  ext i
  have he : siteAt L (k+1) i.val = (L:ℝ)⁻¹ • siteAt L k i.val := by
    rw [siteAt,siteAt,spacing,spacing,pow_succ,mul_inv_rev,smul_smul]
  let d := scalingDimension ε
  let x := siteAt L k i.val
  change ((L:ℝ)^k)^(-d)*(((L:ℝ)^(-d))*DCutoff.eval p.2 ((L:ℝ)⁻¹ • x) + DCutoff.eval p.1 x) =
    ((L:ℝ)^k)^(-d)*DCutoff.eval p.1 x + ((L:ℝ)^(k+1))^(-d)*DCutoff.eval p.2 (siteAt L (k+1) i.val)
  rw [he,pow_succ,Real.mul_rpow (by positivity) hL.le,mul_add,← mul_assoc,add_comm]

include hc ho in
lemma sample_noise (k : ℕ) (ε : ℝ) (c : Site → ℝ) :
    (twistedNoise hs hN (spacing L k) c).map (sample N L k ε) =
      scaleLaw N c ((L:ℝ)^k) (scalingDimension ε) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  have hm : Measurable (fun o : Vector N => smoothField hs (spacing L k) (extend hN o.ofLp)) :=
    (smoothField_measurable hs _).comp ((extend_continuous hN).measurable.comp
      (PiLp.continuous_ofLp _ _).measurable)
  rw [noise_map,Measure.map_map (sample_meas ..) hm,scaleLaw]
  refine congrArg (fun f => (gaussian N c).map f) ?_
  funext x
  apply congrArg (((L:ℝ)^k)^(-scalingDimension ε) • ·)
  ext i
  change interpolate K (spacing L k) (extend hN x.ofLp) (spacing L k • embed i.val) = x i
  rw [interpolate_cardinal hc (by unfold spacing; positivity),extend_self]

def shellAt (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (F : ℝ → ℝ) (ε : ℝ)
    (L : ℕ) (hN : Odd N) (k : ℕ) :=
  twistedNoise hs hN (spacing L k) (twistedStep F (power ε) L N k)

instance shellAt_probability (F : ℝ → ℝ) (ε : ℝ) (L k : ℕ) :
    IsProbabilityMeasure (shellAt hs F ε L hN k) := by unfold shellAt; infer_instance

def stack (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (F : ℝ → ℝ) (ε : ℝ)
    (L : ℕ) (hN : Odd N) (τ : Measure Sm) : ℕ → ℕ → Measure Sm
  | _, 0 => τ
  | k, n+1 => ((shellAt hs F ε L hN k).prod (stack hs F ε L hN τ (k+1) n)).map (mix L ε)

instance stack_probability (F : ℝ → ℝ) (ε : ℝ) (L : ℕ) (τ : Measure Sm)
    [IsProbabilityMeasure τ] (k n : ℕ) : IsProbabilityMeasure (stack hs F ε L hN τ k n) := by
  induction n generalizing k with
  | zero => rw [stack]; infer_instance
  | succ n ih =>
    have := ih (k+1)
    rw [stack]
    exact Measure.isProbabilityMeasure_map (mix_meas ..).aemeasurable

include ho hc in
lemma stack_step (F : ℝ → ℝ) (ε : ℝ) (τ : Measure Sm) [IsProbabilityMeasure τ] (k n : ℕ) :
    (stack hs F ε L hN τ k (n+1)).map (sample N L k ε) =
      scaleLaw N (twistedStep F (power ε) L N k) ((L:ℝ)^k) ((3-2*power ε)/2) ∗
        (stack hs F ε L hN τ (k+1) n).map (sample N L (k+1) ε) := by
  rw [stack,Measure.map_map (sample_meas ..) (mix_meas ..),Contour.dimension,
    ← sample_noise hs hc hN ho,Measure.conv,Measure.map_prod_map _ _ (sample_meas ..) (sample_meas ..),
    Measure.map_map measurable_add ((sample_meas ..).prodMap (sample_meas ..))]
  exact congrArg (fun f => ((shellAt hs F ε L hN k).prod
    (stack hs F ε L hN τ (k+1) n)).map f) (funext (sample_mix ho N k ε))

include ho hc in
theorem stack_assembly (F : ℝ → ℝ) (ε : ℝ) (τ : Measure Sm) [IsProbabilityMeasure τ] (k n : ℕ) :
    assemble F (power ε) L N k ((stack hs F ε L hN τ k n).map (sample N L k ε)) =
      assemble F (power ε) L N (k+n) (τ.map (sample N L (k+n) ε)) := by
  induction n generalizing k with
  | zero => rw [stack,Nat.add_zero]
  | succ n ih =>
    have h := ih (k+1)
    rw [assemble,show k+1+n = k+(n+1) by omega] at h
    rw [stack_step hs hc hN ho]
    exact h

def stacked (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (F : ℝ → ℝ) (ε : ℝ) (hq : Odd q)
    (ho : Odd L) (J : ℕ) :=
  stack hs F ε L (hq.mul (ho.pow (n := J))) (End.law hs F (power ε) hq (ho.pow (n := J))) 0 J

include hc in
theorem initial_stack (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (hq : Odd q) {J : ℕ} (hJ : J ≠ 0) :
    (stacked hs F ε hq ho J).map (sample (q*L^J) L 0 ε) =
      ProbabilityTheory.multivariateGaussian 0 (operator (q*L^J) (power ε))⁻¹ := by
  let τ := End.law hs F (power ε) hq (ho.pow (n := J))
  let _ : IsProbabilityMeasure τ := by unfold τ End.law; infer_instance
  have h := stack_assembly hs hc (hq.mul (ho.pow (n := J))) ho F ε τ 0 J
  rw [zero_add,assemble,id_eq] at h
  refine h.trans ?_
  have ht : τ.map (sample (q*L^J) L J ε) =
      scaleLaw (q*L^J) (lastCov F (power ε) q (L^J)) ((L:ℝ)^J) ((3-2*power ε)/2) := by
    unfold τ End.law
    rw [Nat.cast_pow,Contour.dimension]
    exact sample_noise hs hc _ ho _ _ _
  rw [ht]
  exact assemble_law hB hF hn (power_interval he) ho hq hJ

end
end ConformalQFT.Lattice.Mesh
