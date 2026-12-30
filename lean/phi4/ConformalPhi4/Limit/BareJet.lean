import ConformalPhi4.Limit.RootSwap

/-! 裸下端的相减二阶变分，全程在有限距离管内或单点积分。
q 仅扩大已经去体积的根积分区域。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

def bareJet (D : DCutoff) (Δ Λ s : ℝ) (f : Test) (r : ResponseFields) (z : E3) :=
  rootSpread D Δ s Prod.fst Prod.snd r.Q z +
    2 * rootSpread D Δ s Prod.fst Prod.snd (sourceField (bareSource Λ Δ f) r.V) z -
    rootSpread D Δ s id id r.H z

def bareJetDiff (D : DCutoff) (Δ Λ s l α : ℝ) (b : R3) (f : Test) (r : ResponseFields)
    (q : ℕ) :=
  ∫ z in Metric.closedBall (0:E3) q, rootIntegrand D l α b (bareJet D Δ Λ s f r) z

variable {s l Λ : ℝ} {f : Test} {r : ResponseFields}

theorem bare_jet_integral (D : DCutoff) (Δ : ℝ) (hs : 0 < s) (ht : s ≤ 1)
    (hl : 0 < Λ) (he : l*s = Λ⁻¹) (α : ℝ) (b : R3) (hf : HasCompactSupport f)
    (hr : RegularFields r) (hi : Tails r s) :
    let F := rootIntegrand D l α b (bareJet D Δ Λ s f r)
    Integrable F ∧ -(∫ z, F z)/2 = bareInfrared D Δ Λ s α b f r := by
  intro F
  let j := bareSource Λ Δ f
  have hj : Continuous j := sm_cont (bareTest Λ Δ f)
  let B := rootIntegrand D l α b (rootSpread D Δ s Prod.fst Prod.snd r.Q)
  let J := rootIntegrand D l α b (rootSpread D Δ s Prod.fst Prod.snd (sourceField j r.V))
  let H := rootIntegrand D l α b (rootSpread D Δ s id id r.H)
  obtain ⟨hB,eB⟩ := root_swap D Δ hs ht he α b measurable_fst measurable_snd hr.pair.1 hi.pair
  obtain ⟨hJ,eJ⟩ := root_swap D Δ hs ht he α b measurable_fst measurable_snd
    (sourceField_meas hj hr.odd) (source_tube s hj (bare_cs Δ hl hf) hr.odd)
  obtain ⟨hH,eH⟩ := diag_swap D Δ hs ht he α b hr.diag.1 hi.diag
  have e : F = fun z => B z + 2 * J z - H z := by
    funext z
    simp only [F,B,J,H,rootIntegrand,bareJet,j]; ring
  rw [e]
  have h1 : Integrable (fun z => B z + 2 * J z) := hB.add (hJ.const_mul 2)
  have ej : (∫ z, J z) = lowerSource D Δ Λ s α b f r.V := by
    refine eJ.trans ?_
    exact integral_congr_ae (ae_of_all _ fun p => (mul_assoc _ _ _).symm)
  refine ⟨h1.sub hH,?_⟩
  have hj2 : Integrable (fun z => (2:ℝ) * J z) := hJ.const_mul (2:ℝ)
  have heb : Integrable B := hB
  rw [integral_sub h1 (show Integrable H from hH),integral_add heb hj2,integral_const_mul,ej]
  unfold B H
  rw [eB,eH,bareInfrared]
  ring

lemma scale_cancel {L : ℕ} (hl : 1 ≤ L) (n m : ℕ) :
    (L:ℝ)^m * lowerScale L n m = ((L:ℝ)^n)⁻¹ := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  rw [lowerScale,pow_add,mul_inv,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

theorem bare_jet_limit (D : DCutoff) (Δ : ℝ) {L : ℕ} (hl : 1 ≤ L) (n m : ℕ)
    (α : ℝ) (b : R3) (hf : HasCompactSupport f)
    (hr : RegularFields r) (hi : Tails r (lowerScale L n m)) :
    let Λ := (L:ℝ)^n
    let s := lowerScale L n m
    Tendsto (fun q => -(bareJetDiff D Δ Λ s ((L:ℝ)^m) α b f r q)/2) atTop
      (𝓝 (bareInfrared D Δ Λ s α b f r)) := by
  intro Λ s
  have hp := pow_pos (by exact_mod_cast hl : (0:ℝ)<L) n
  obtain ⟨h,e⟩ := bare_jet_integral D Δ (lowerScale_pos hl n m) (lowerScale_le hl n m)
    hp (scale_cancel hl n m) α b hf hr hi
  exact e ▸ root_exhaust h

end
end ConformalPhi4.Limit
