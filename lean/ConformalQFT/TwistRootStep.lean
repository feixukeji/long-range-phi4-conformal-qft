import ConformalQFT.TwistRootProduct
import ConformalQFT.TwistRootDisk

/-! One step with the numerical weights of the quotient tree sums,
including the scalar division on each parent. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open JetN ActBound
open Volume (Slice reg Pol Activities children Local inNoise fibreLoss stepCost diskRate)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 1400
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance meshPotential meshExtract Volume.fibreLoss Dg
local instance (priority := high) rootStepEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {S : System} [NeZero S.L] {g m κ h p R : ℝ} {a : ℕ} [NeZero a] {γ : Measure Sm}
    {K : Activities (a*S.L)} {u : Pol (a*S.L) ℝ}

lemma extract_jet (k : ℕ) (ha : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (hu : S.Tuned g m) (hh : 0 < h) (hR : 1 < R)
    (hst : Counterterm.Stable (hσ := (by decide : 2 ≤ 6))
      10 (depth S k*S.L) S.L false h κ R (coupling S g m k) (scaledMass S g m k)
      (C S (k+1) 0) (counter S g m k))
    (hz : ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ Real.log 2)
    (J : Sm → Activities (a*S.L)) {w : Pol a ℝ} (hw : ∀ Y, 0 ≤ w Y)
    (hj : ∀ Y, JetBd h κ Y (fun φ => (slice S g m k a φ).integrated γ (J φ) Y) (w Y))
    (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => (slice S g m k a φ).output γ (J φ) X)
      (Volume.exCost (diskRate R) w X) := by
  have hd := disk k ha ht hu hh hst
  have he' := hd.extracted hR
    (K := fun φ => (slice S g m k a φ).integrated γ (J φ)) hj X
  let z := (∏ i ∈ X, (slice S g m k a 0).vac i)⁻¹
  have hc : ‖z‖ ≤ 2^X.card := by
    unfold z
    rw [← prod_inv_distrib,norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => vacuum_inv k ha ht hu hz _)
  have hr : 0 ≤ diskRate R := by
    have : 0 < R := by linarith
    unfold diskRate; positivity
  have hn' : ∀ Y, 0 ≤ (w + Volume.jpCost a (diskRate R)) Y :=
    fun Y => add_nonneg (hw Y) (nact_nonneg (fun _ => hr) _)
  refine ((he'.smul z).mono (r := Volume.exCost (diskRate R) w X)
    (mul_le_mul_of_nonneg_right hc (nact_nonneg (by rintro (Y|W); exact hn' Y; exact hr) _))).congr ?_
  intro φ hφ
  have h₁ : (slice S g m k a φ).vac = (slice S g m k a 0).vac := by
    funext i; simp only [Slice.vac,slice]
  have h₂ : (slice S g m k a φ).grouped = fun i => Complex.exp (baseLog S g m k φ i) :=
    funext (grouped S g m k hφ)
  have h₃ : (slice S g m k a φ).factor = fun W i => Complex.exp (counterLog S g m k φ W i) :=
    funext fun W => funext (factor_eq S g m k φ W)
  rw [Slice.output,h₁,h₂,h₃]

theorem output_jet (k : ℕ) (ha : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (hu : S.Tuned g m) (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h) (hκ : 0 < κ)
    (hp : 0 ≤ p) (hR : 1 < R)
    (hγ : ∀ᵐ ζ ∂γ, twistedField (↑(a*S.L):ℝ) ζ)
    (hi : ∀ Y : Finset (Volume.Site a), ∀ ψ, Integrable (full S.L S.ε κ Y ψ) γ ∧
      (∫ ζ, full S.L S.ε κ Y ψ ζ ∂γ) ≤ 2^(children S.L Y).card * reg κ Y ψ)
    (hv : ∀ l x, BMS.Order.fieldJet 10 h (baseWeight S g m k l) x ≤ ENNReal.ofReal 2)
    (hb : ∀ l, BMS.Order.jointNorm 10 h κ (fluctuationStrength S.L S.ε κ)
      (changeWeight S g m k l) ≤ ENNReal.ofReal p)
    (hst : Counterterm.Stable (hσ := (by decide : 2 ≤ 6))
      10 (depth S k*S.L) S.L false h κ R (coupling S g m k) (scaledMass S g m k)
      (C S (k+1) 0) (counter S g m k))
    (hz : ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ Real.log 2)
    (hm : Local K) (hk : ∀ Y, JetBd h κ Y (K Y) (u Y)) (hn : ∀ Y, 0 ≤ u Y)
    (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => (slice S g m k a φ).output γ (inNoise (L := S.L) S.ε φ K) X)
      (stepCost a S.L (fibreLoss S.L) p (diskRate R) u X) := by
  refine extract_jet (w := Volume.fluctCost a S.L (fibreLoss S.L) p u) (γ := γ)
    k ha ht hu hh hR hst hz (fun φ => inNoise (L := S.L) S.ε φ K)
    ?_ (integrated_jet S g m k he hh hκ hp hb hk hn hγ hi hv hm) X
  have hf := zero_le_one.trans (Volume.fibreLoss_one S.L)
  refine fun Y => nact_nonneg ?_ Y
  rintro (W|i)
  · exact mul_nonneg (pow_nonneg hf _) (hn W)
  exact mul_nonneg hf hp

end
end ConformalQFT.Lattice.Mesh.Quotient
