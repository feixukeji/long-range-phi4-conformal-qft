import ConformalQFT.TwistedStack

/-! The remaining signed Gaussian law after any number of integrations.
The recursion is stated with the current coarse period, so it also
applies to winding sets without a change of block representatives. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option Elab.async false

def side (q L : ℕ) : ℕ → ℕ
  | 0 => q
  | n+1 => side q L n * L

theorem side_eq (q L n : ℕ) : side q L n = q*L^n := by
  induction n with
  | zero => simp [side]
  | succ n ih => rw [side,ih,pow_succ,mul_assoc]

instance side_ne (q L n : ℕ) [NeZero q] [NeZero L] : NeZero (side q L n) := by
  rw [side_eq]; infer_instance

variable {K : 𝓢(ℝ,ℝ)} {q L : ℕ} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) (hq : Odd q)

include hq in
lemma side_odd (ho : Odd L) (n : ℕ) : Odd (side q L n) := by
  rw [side_eq]; exact hq.mul ho.pow

lemma side_big (ho : Odd L) (n : ℕ) : q ≤ side q L n := by
  rw [side_eq]; exact Nat.le_mul_of_pos_right _ (pow_pos ho.pos _)

def remainderLaw (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) (hq : Odd q) (k n : ℕ) :=
  stack hs S.F S.ε S.L ((side_odd hq S.odd n).mul (S.odd.pow (n := k)))
    (End.law hs S.F (power S.ε) hq (S.odd.pow (n := k+n))) k n

instance remainder_probability (k n : ℕ) : IsProbabilityMeasure (remainderLaw hs S hq k n) := by
  unfold remainderLaw; infer_instance

lemma remainder_start (n : ℕ) :
    remainderLaw hs S hq 0 n = stacked hs S.F S.ε hq S.odd n := by
  unfold remainderLaw stacked
  simp only [side_eq,pow_zero,mul_one,zero_add]

lemma remainder_end (k : ℕ) :
    remainderLaw hs S hq k 0 = End.law hs S.F (power S.ε) hq (S.odd.pow (n := k)) := by
  rw [remainderLaw,stack]

def fluctuationLaw (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) (hq : Odd q) (k n : ℕ) :=
  boxNoise hs S.F (power S.ε) (side_odd hq S.odd n) S.odd k

instance fluctuation_probability (k n : ℕ) : IsProbabilityMeasure (fluctuationLaw hs S hq k n) := by
  unfold fluctuationLaw; infer_instance

private lemma stack_congr {F : ℝ → ℝ} {ε : ℝ} {a b : ℕ} {ha : Odd a} {hb : Odd b}
    {τ μ : Measure Sm} {k n : ℕ} (h : a = b) (ht : τ = μ) :
    stack hs F ε L ha τ k n = stack hs F ε L hb μ k n := by
  subst b μ; rfl

lemma remainder_step (k n : ℕ) :
    remainderLaw hs S hq k (n+1) =
      ((fluctuationLaw hs S hq k n).prod (remainderLaw hs S hq (k+1) n)).map (mix S.L S.ε) := by
  have ht : End.law hs S.F (power S.ε) hq (S.odd.pow (n := k+(n+1))) =
      End.law hs S.F (power S.ε) hq (S.odd.pow (n := k+1+n)) := by
    simp only [show k+(n+1) = k+1+n by omega]
  unfold remainderLaw
  rw [stack]
  apply congrArg (Measure.map (mix S.L S.ε))
  refine congrArg ((fluctuationLaw hs S hq k n).prod) (stack_congr hs ?_ ht)
  rw [side,mul_assoc,pow_succ']

lemma remainder_twisted (k n : ℕ) :
    ∀ᵐ φ ∂remainderLaw hs S hq k n, twistedField (side q S.L n) φ := by
  induction n generalizing k with
  | zero =>
    rw [remainder_end,side]
    exact End.law_twisted ..
  | succ n ih =>
    rw [remainder_step,side,ae_map_iff (mix_meas ..).aemeasurable (twisted_measurable _)]
    have ht : ∀ᵐ ζ ∂fluctuationLaw hs S hq k n, twistedField (↑(side q S.L n*S.L):ℝ) ζ := by
      rw [Nat.cast_mul]
      exact box_twisted ..
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae (ih (k+1))] with p hf hc
    exact add_twisted (down_twisted S.odd.pos _ hc) hf

lemma integrate_step {k n : ℕ} {G : Sm → ℂ}
    (hi : Integrable G (remainderLaw hs S hq k (n+1))) :
    let f := fun φ => ∫ ζ, G (Volume.down S.L S.ε φ + ζ) ∂fluctuationLaw hs S hq k n
    Integrable f (remainderLaw hs S hq (k+1) n) ∧
      (∫ φ, G φ ∂remainderLaw hs S hq k (n+1)) =
      ∫ φ, f φ ∂remainderLaw hs S hq (k+1) n := by
  rw [remainder_step] at hi ⊢
  rw [integral_map (mix_meas ..).aemeasurable hi.aestronglyMeasurable]
  have hu := hi.comp_measurable (mix_meas ..)
  exact ⟨hu.integral_prod_right,integral_prod_symm _ hu⟩

end
end ConformalQFT.Lattice.Mesh.Quotient
