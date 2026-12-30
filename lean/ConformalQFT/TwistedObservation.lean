import ConformalQFT.TwistedRatio

/-! Laplace transforms at the bare spacing and at positive observation
depth. The expectation on the right is against the remaining shells
and the terminal field. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Classical Moving SpinCompact
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos

def dressed {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System)
    [NeZero S.L] (g m : ℝ) (k : ℕ) {a : ℕ} [NeZero a] (ha : Odd a) (j : Sm → ℝ)
    (ψ φ : Sm) : ℂ := (Real.exp (j φ) : ℂ) * gas hs S g m k ha (φ+ψ)

def cylinder {E : Finset Site} (b : E → ℝ) (φ : Sm) :=
  ∑ i : E, b i * DCutoff.eval φ (embed i.val)

lemma cylinder_eval {E : Finset Site} (b : E → ℝ) {a : ℕ} (ha : Odd a)
    (hE : E ⊆ cube (a/2)) (L : ℕ) (ε : ℝ) (φ : Sm) :
    linear b (extend ha (sample a L 0 ε φ).ofLp) = cylinder b φ := by
  refine Finset.sum_congr rfl fun i _ => congrArg (b i * ·) ?_
  let x : Box a := ⟨i.val,hE i.property⟩
  refine (extend_self ha _ x).trans ?_
  change sample a L 0 ε φ x = _
  simp only [Prefix.sample_eval,pow_zero,Nat.cast_one,Real.one_rpow,one_mul,point,inv_one,one_smul]
  rfl

variable {a q L : ℕ} [NeZero q] {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (hq : Odd q) (ho : Odd L)
    (hl : 1 < L) (hg : 0 < g) (m : ℝ)

include hc hB hF hg in
theorem fixed_observation (n : ℕ) (hn' : n ≠ 0) {E : Finset Site} (b : E → ℝ)
    (hE : E ⊆ cube (side q L n / 2)) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let ha := side_odd hq S.odd n
    let P := remainderLaw hs S hq 0 n
    let Z := gas hs S g m 0 ha
    let W := dressed hs S g m 0 ha (cylinder b) 0
    Integrable Z P ∧ Integrable W P ∧ (∫ φ, Z φ ∂P) ≠ 0 ∧
      (↑(∫ σ, Real.exp (linear b σ) ∂signedLaw (power ε) g m ha) : ℂ) =
        (∫ φ, W φ ∂P) / ∫ φ, Z φ ∂P := by
  intro S _ ha P Z W
  have hp := remainder_assembly hs hc hB hF hn (κ := κ) (c := c) he hq ho 0 n (by omega)
  dsimp only at hp
  rw [pow_zero,mul_one] at hp
  have hv : C S 0 0 = variance (power ε) := initial_variance S he F.continuous.measurable hn
  have hz : ∀ᵐ φ ∂P, (early S g m (side q S.L n) 0 φ : ℂ) = 1 * Z φ := by
    filter_upwards [remainder_twisted hs S hq 0 n] with φ hφ
    rw [one_mul,show Z φ = _ from gas_bare hs S g m ha hv hφ]
    simp only [early,prefixLaw,assemble,id_eq,integral_dirac]
    rfl
  let u := fun x : Vector (side q S.L n) => linear b (extend ha x.ofLp)
  have hw : ∀ᵐ φ ∂P, (↑(∫ x, Real.exp (u x) * weight (power S.ε) g m (side q S.L n) x
      ∂prefixLaw S (side q S.L n) 0 φ) : ℂ) = 1 * 1 * W φ := by
    filter_upwards [hz] with φ hφ
    simp only [early,prefixLaw,assemble,id_eq,integral_dirac] at hφ ⊢
    simp only [u,cylinder_eval b ha hE,Complex.ofReal_mul,hφ,one_mul,W,dressed,add_zero,Z]
  have h := ratio (S := S) ha 0 P hp hg m (linear_continuous b).measurable
    (signed_linear_int ha (power ε) hg m b) (u := u) (fun _ => rfl) one_ne_zero one_ne_zero hz hw
  simpa only [one_mul] using! h

include hc hB hF hl hg in
theorem observation (k n : ℕ) (hk : k ≠ 0) (hb : 29 ≤ side q L n) (f : Test)
    (hcomp : HasCompactSupport f) (hf : ∀ x, (side q L n : ℝ)/4 ≤ ‖x‖ → f x = 0)
    (ψ : Sm) (hψ : twistedField (side q L n) ψ)
    (hx : ∀ i : Box (side q L n*L^k), DCutoff.eval ψ (point (L^k) i.val) =
      shift F (power ε) L k f (point (L^k) i.val)) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let a := side q S.L n
    let ha := side_odd hq S.odd n
    let P := remainderLaw hs S hq k n
    let Z := gas hs S g m k ha
    let W := dressed hs S g m k ha (pairing (L^k) f) ψ
    (∀ φ, twistedField a φ →
      (early S g m (a*S.L^k) k φ : ℂ) = scalar S g m k a * Z φ) →
    Integrable Z P ∧ Integrable W P ∧ (∫ φ, Z φ ∂P) ≠ 0 ∧
      (↑(∫ σ, Real.exp (sampled (dim ε) ((L:ℝ)^k) f σ)
        ∂signedLaw (power ε) g m (ha.mul (ho.pow (n := k)))) : ℂ) =
        (Real.exp (quadraticShift F (power ε) L k f / 2) : ℂ) *
          ((∫ φ, W φ ∂P) / ∫ φ, Z φ ∂P) := by
  intro S _ a ha P Z W hearly
  let N := a*L^k
  have ho' : Odd N := ha.mul ho.pow
  let J := sampled (dim ε) ((L:ℝ)^k) f
  let u := line (N := N) (L^k) (scalingDimension ε) f
  have hv : ∀ x : Vector N, J (extend ho' x.ofLp) = u x := by
    intro x
    unfold J
    rw [← Nat.cast_pow]
    exact sampled_line ha ho.pow (dim ε) f hf x
  obtain ⟨E,b,heq⟩ := sample_linear (dim ε) (pow_pos (by exact_mod_cast ho.pos : (0:ℝ) < L) k) hcomp
  have hj : Measurable J := by unfold J; rw [heq]; exact (linear_continuous b).measurable
  have hi : Integrable (fun σ => Real.exp (J σ)) (signedLaw (power ε) g m ho') := by
    unfold J; rw [heq]; exact signed_linear_int ho' _ hg _ b
  have hp := remainder_assembly hs hc hB hF hn (κ := κ) (c := c) he hq ho k n (by omega)
  refine ratio (S := S) ho' k P hp hg m hj hi hv (scalar_ne S g m k a)
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    ((remainder_twisted hs S hq k n).mono hearly) ?_
  filter_upwards [remainder_twisted hs S hq k n] with φ hφ
  have h := translate_prefix hB hF hn he ha ho hl hb k hk f hf φ ψ hx
    (weight (power ε) g m N) (weight_meas ..)
  have e : (∫ x, Real.exp (u x) * weight (power S.ε) g m N x ∂prefixLaw S N k φ) =
      Real.exp (quadraticShift F (power ε) L k f / 2 + pairing (L^k) f φ) *
        early S g m N k (φ+ψ) := h
  have e' : (early S g m N k (φ+ψ) : ℂ) = scalar S g m k a * Z (φ+ψ) :=
    hearly _ (add_twisted hφ hψ)
  rw [e,Real.exp_add,Complex.ofReal_mul,Complex.ofReal_mul,e']
  change _ = _ * ((Real.exp (pairing (L^k) f φ) : ℂ) * Z (φ+ψ))
  ring

end
end ConformalQFT.Lattice.Mesh.Quotient
