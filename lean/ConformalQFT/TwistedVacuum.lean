import ConformalQFT.TwistedPrefix
import ConformalQFT.TwistTranslate

/-! Removing only the field-independent factors in the integrated
bare action. In particular the remaining gas is nonzero at all twisted
backgrounds and depends there only on mesh values. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos

variable {a q L : ℕ} {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    {S : System} [NeZero S.L] {g m : ℝ}

def scalar (S : System) [NeZero S.L] (g m : ℝ) : ℕ → (a : ℕ) → [NeZero a] → ℂ
  | 0, _, _ => 1
  | k+1, a, _ => scalar S g m k (a*S.L) * vac S g m k a

lemma scalar_ne (S : System) [NeZero S.L] (g m : ℝ) (k a : ℕ) [NeZero a] :
    scalar S g m k a ≠ 0 := by
  induction k generalizing a with
  | zero => rw [scalar]; exact one_ne_zero
  | succ k ih => rw [scalar]; exact mul_ne_zero (ih _) (vac_ne S g m k a)

include hc in
theorem early_gas (hv : C S 0 0 = variance (power S.ε)) (hg : 0 < g)
    (hstep : ∀ k, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a → ∀ φ, twistedField a φ →
      (∫ ζ, gas hs S g m k (ha.mul S.odd) (Volume.down S.L S.ε φ+ζ) ∂shell hs S k ha) =
        vac S g m k a * gas hs S g m (k+1) ha φ)
    (k : ℕ) [NeZero a] (ha : Odd a) (hb : 29 ≤ a) (φ : Sm) (hp : twistedField a φ) :
    (early S g m (a*S.L^k) k φ : ℂ) = scalar S g m k a * gas hs S g m k ha φ := by
  induction k generalizing a φ with
  | zero =>
    rw [pow_zero,mul_one,scalar,one_mul,gas_bare hs S g m ha hv hp]
    simp only [early,prefixLaw,assemble,id_eq,integral_dirac]
    rfl
  | succ k ih =>
    rw [early_step hs S hc hg m ha k φ,← integral_complex_ofReal,scalar,mul_assoc (scalar ..),
      ← hstep k ha hb φ hp,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [box_twisted ha S.odd hs S.F (power S.ε) k] with ζ hz
    exact ih (ha.mul S.odd) (hb.trans (Nat.le_mul_of_pos_right _ S.odd.pos)) _
      (add_twisted (down_twisted S.odd.pos _ hp) (by rw [Nat.cast_mul]; exact hz))

omit [NeZero S.L] in
lemma early_pos (S : System) (hg : 0 < g) (m : ℝ) (N k : ℕ) (φ : Sm) :
    0 < early S g m N k φ := by
  refine (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le)
    (weight_int (power S.ε) hg m (prefixLaw S N k φ))).mpr ?_
  change 0 < (prefixLaw S N k φ) (Function.support (weight (power S.ε) g m N))
  rw [show Function.support (weight (power S.ε) g m N) = univ from
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne',measure_univ]
  exact one_pos

lemma gas_mesh [NeZero a] (ha : Odd a) (k : ℕ)
    (he : ∀ φ, twistedField a φ →
      (early S g m (a*S.L^k) k φ : ℂ) = scalar S g m k a * gas hs S g m k ha φ)
    {φ ψ : Sm} (hp : twistedField a φ) (ht : twistedField a ψ)
    (hx : ∀ i : Box (a*S.L^k), DCutoff.eval φ (point (S.L^k) i.val) =
      DCutoff.eval ψ (point (S.L^k) i.val)) :
    gas hs S g m k ha φ = gas hs S g m k ha ψ := by
  have h : sample (a*S.L^k) S.L k S.ε φ = sample (a*S.L^k) S.L k S.ε ψ := by
    simp only [sample,siteAt_eq,hx]
  apply mul_left_cancel₀ (scalar_ne S g m k a)
  rw [← he _ hp,← he _ ht,early,early,prefixLaw,prefixLaw,h]

variable (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (hq : Odd q) (ho : Odd L)

include hc hB hF in
theorem remainder_assembly (k n : ℕ) (hj : k+n ≠ 0) :
    let S := actual hs hn ho he κ c
    let N := side q L n * L^k
    assemble F (power ε) L N k ((remainderLaw hs S hq k n).map (sample N L k ε)) =
      ProbabilityTheory.multivariateGaussian 0 (operator N (power ε))⁻¹ := by
  intro S N
  let τ := End.law hs F (power ε) hq (ho.pow (n := k+n))
  refine (stack_assembly hs hc ((side_odd hq ho n).mul (ho.pow (n := k))) ho F ε τ k n).trans ?_
  have hN : N = q*L^(k+n) := by
    unfold N; rw [side_eq,mul_assoc,← pow_add,add_comm n]
  have ht (M : ℕ) (h : M = q*L^(k+n)) :
      assemble F (power ε) L M (k+n) (τ.map (sample M L (k+n) ε)) =
        ProbabilityTheory.multivariateGaussian 0 (operator M (power ε))⁻¹ := by
    subst M
    unfold τ End.law
    rw [Nat.cast_pow]
    change assemble _ _ _ _ _ ((twistedNoise hs _ (spacing L (k+n)) _).map _) = _
    rw [sample_noise hs hc _ ho,← Contour.dimension]
    exact assemble_law hB hF hn (power_interval he) ho hq hj
  exact ht N hN

end
end ConformalQFT.Lattice.Mesh.Quotient
