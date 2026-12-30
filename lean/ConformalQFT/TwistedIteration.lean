import ConformalQFT.TwistedEnvelope
import ConformalQFT.TwistedPrincipal

/-! A scalar and a single marked activity. The scalar part of the
unperturbed integrand is advanced by the ordinary gas identity. Only
the difference of the source exponential from one creates a new mark. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Activities Local Sees At Carries Supported project block reg parent localRing
  regionAt nextRegion observe reduce_rep rep down Marked)
open Cluster Polymer Extraction Ins
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) iterationEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

abbrev PairData (a : ℕ) := ℂ × Activities a

def center : Finset Blk := {block 0 0}

variable {a : ℕ} [NeZero a] {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (ha : Odd a)

def value (j : Sm → ℝ) (p : PairData a) (φ : Sm) :=
  exponent j φ * (p.1 * gas hs S g m k ha φ + marked hs S g m k ha p.2 φ)

def increment (B : Finset Blk) (W : Activities (a*S.L)) : ℂ :=
  if B = center then projectValue hs S k ha W else 0

def transfer (B : Finset Blk) (j : Sm → ℝ) (p : PairData (a*S.L)) : PairData a :=
  let α := increment hs S k ha B p.2
  let U := seed hs S g m k (ha.mul S.odd) B 0
  let U' := seed hs S g m (k+1) ha (nextRegion S.L B) 0
  (p.1 + α, (forward hs S g m k ha (exponent j) p.2 - α • U') +
    p.1 • forward hs S g m k ha (error j) U)

def march (B : Finset Blk) (j : Sm → ℝ) (ψ : ℕ → Sm) :
    ℕ → {a : ℕ} → [NeZero a] → Odd a → PairData a
  | 0, a, _, ha => (0,seed hs S g m k ha B (ψ a))
  | i+1, _, _, ha => transfer hs S g m (k+i) ha (regionAt S.L B i)
      (source S.L S.ε j i) (march B j ψ i (ha.mul S.odd))

lemma unit_mark (B : Finset Blk) (φ : Sm) :
    marked hs S g m k ha (seed hs S g m k ha B 0) φ = gas hs S g m k ha φ := by
  have h : End.evalA (seed hs S g m k ha B 0) φ =
      unitA Adj univ (weights S g m k a φ) (End.evalA (torus hs S g m k ha) φ) (project a B) := by
    funext X
    rw [End.evalA,seed,add_zero,Volume.unit_local (subset_univ X)]
  rw [marked,h,Volume.unit,gas]

lemma marked_affine (U V W : Activities a) (b c : ℂ) (φ : Sm) :
    marked hs S g m k ha ((U - b • V) + c • W) φ =
      (marked hs S g m k ha U φ - b * marked hs S g m k ha V φ) +
        c * marked hs S g m k ha W φ := by
  simp only [marked,Marked,insertOne,End.evalA,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_sum,mul_assoc]

lemma transfer_value (B : Finset Blk) (j : Sm → ℝ) (p : PairData (a*S.L)) (φ : Sm) :
    let U := seed hs S g m k (ha.mul S.odd) B 0
    value hs S g m (k+1) ha (j ∘ down S.L S.ε) (transfer hs S g m k ha B j p) φ =
      exponent j (down S.L S.ε φ) * (p.1 * gas hs S g m (k+1) ha φ +
        marked hs S g m (k+1) ha (forward hs S g m k ha (exponent j) p.2) φ +
        p.1 * marked hs S g m (k+1) ha (forward hs S g m k ha (error j) U) φ) := by
  intro U
  simp only [value,transfer,marked_affine,unit_mark]
  have he : exponent (j ∘ down S.L S.ε) φ = exponent j (down S.L S.ε φ) := rfl
  rw [he]
  unfold U
  ring

lemma march_zero {B : Finset Blk} {j : Sm → ℝ} {ψ : ℕ → Sm}
    (hl : Local (torus hs S g m k ha)) (ho : Outside a B (ψ a)) :
    value hs S g m k ha j (march hs S g m k B j ψ 0 ha) = dressed hs S g m k ha j (ψ a) := by
  funext φ
  simp only [value,march,zero_mul,zero_add,dressed,split_seed hs hl ho,exponent]

lemma march_carries (B : Finset Blk) (j : Sm → ℝ) (ψ : ℕ → Sm) (i : ℕ) :
    Carries (march hs S g m k B j ψ i ha).2 (regionAt S.L B i) := by
  induction i generalizing a with
  | zero => rw [march]; exact seed_carries hs (S := S) (ha := ha) (g := g) (m := m) (k := k) (ψ a) B
  | succ i ih =>
    rw [march,Volume.regionAt_succ]
    intro b hb X hx
    have hu := forward_carries hs (ha := ha) (g := g) (m := m) (k := k+i)
      (ih (ha.mul S.odd)) (exponent (source S.L S.ε j i)) b hb X hx
    have hv := seed_carries hs (S := S) (g := g) (m := m) (k := k+i+1) (ha := ha)
      0 (nextRegion S.L (regionAt S.L B i)) b hb X hx
    have hw := forward_carries hs (ha := ha) (g := g) (m := m) (k := k+i)
      (seed_carries hs (S := S) (g := g) (m := m) (k := k+i) (ha := ha.mul S.odd)
        0 (regionAt S.L B i)) (error (source S.L S.ε j i)) b hb X hx
    simp only [transfer,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hu,hv,hw,smul_zero,sub_zero,add_zero]

lemma integrate_value {B : Finset Blk} {j : Sm → ℝ} {M : ℝ}
    (hj : Atomic B j M) (p : PairData (a*S.L)) (φ : Sm)
    (hz : Integrable (fun ζ => gas hs S g m k (ha.mul S.odd) (down S.L S.ε φ+ζ)) (shell hs S k ha))
    (he : (∫ ζ, gas hs S g m k (ha.mul S.odd) (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * gas hs S g m (k+1) ha φ)
    (hw : ∀ f W, (f = exponent j ∧ W = p.2) ∨
      (f = error j ∧ W = seed hs S g m k (ha.mul S.odd) B 0) →
      let F := fun ζ => f ζ * marked hs S g m k (ha.mul S.odd) W (down S.L S.ε φ+ζ)
      Integrable F (shell hs S k ha) ∧ (∫ ζ, F ζ ∂shell hs S k ha) =
        vac S g m k a * marked hs S g m (k+1) ha (forward hs S g m k ha f W) φ) :
    (∫ ζ, value hs S g m k (ha.mul S.odd) j p (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * value hs S g m (k+1) ha (j ∘ down S.L S.ε)
        (transfer hs S g m k ha B j p) φ := by
  let η := down S.L S.ε φ
  let U := seed hs S g m k (ha.mul S.odd) B 0
  let Z := fun ζ => gas hs S g m k (ha.mul S.odd) (η+ζ)
  let T := fun (f : Sm → ℂ) W ζ => f ζ * marked hs S g m k (ha.mul S.odd) W (η+ζ)
  obtain ⟨hi,hi'⟩ := hw (exponent j) p.2 (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨hu,hu'⟩ := hw (error j) U (Or.inr ⟨rfl,rfl⟩)
  have e (ζ) : value hs S g m k (ha.mul S.odd) j p (down S.L S.ε φ+ζ) =
      exponent j η * (p.1 * Z ζ + T (exponent j) p.2 ζ + p.1 * T (error j) U ζ) := by
    simp only [value,Z,T,U,η,unit_mark,error,Pi.sub_apply,Pi.one_apply,exponent,hj.add,
      Real.exp_add,Complex.ofReal_mul]
    ring
  simp_rw [e]
  unfold Z T η
  dsimp only at hi' hu'
  erw [integral_const_mul,integral_add ((hz.const_mul p.1).add hi) (hu.const_mul p.1),
    integral_add (hz.const_mul p.1) hi,integral_const_mul,integral_const_mul,he,hi',hu',
    transfer_value]
  unfold U
  ring

end
end ConformalQFT.Lattice.Mesh.Quotient
