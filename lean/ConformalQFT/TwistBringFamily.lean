import ConformalQFT.TwistBringTerm
import ConformalQFT.TwistBringAnchor

/-! Simultaneous estimates of the ordinary and one-mark integrals.
The latter pays `δ` on all but one of the objects of the family. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Cluster Polymer Extraction Reblock
open Volume (Adj children parent Activities Pol Local reg CubeBound along)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance meshPotential
attribute [local instance high] bringEq

variable {a : ℕ} [NeZero a] (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ)
    {V W : Activities (a*S.L)} {w : Pol (a*S.L) ℝ}
    {h κ p δ ρ : ℝ} {γ : Measure Sm} {r : Sm → ℝ} {j : Sm → ℂ}

theorem family_bounds (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h) (hk : 0 < κ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hp : 0 ≤ p)
    (hb : ∀ l, BMS.Order.jointNorm 10 h κ (fluctuationStrength S.L S.ε κ)
      (changeWeight S g m k l) ≤ ENNReal.ofReal (δ*p))
    (hγ : ∀ᵐ ζ ∂γ, twistedField (↑(a*S.L):ℝ) ζ)
    (hi : ∀ {X : Finset (Volume.Site a)} {Y}, Y ⊆ children S.L X →
      ∀ ψ, Integrable (fun ζ => jr S.L S.ε κ Y ψ ζ ^ 3) γ ∧
      (∫ ζ, jr S.L S.ε κ Y ψ ζ ^ 3 ∂γ) ≤ 2^Y.card * reg κ X ψ)
    (hf : ∀ {X : Finset (Volume.Site a)} {Y}, Y ⊆ children S.L X →
      ∀ {φ f : Sm}, twistedField a φ → Direction h X f →
      let F := along (Gain.freePart S g m k X Y) φ f
      ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^X.card)
    (hn : ∀ Y, 0 ≤ w Y) (hm : Local V) (hv : ∀ Y, JetBd h κ Y (V Y) (δ*w Y))
    (i : Volume.Site (a*S.L)) (hl : Local W) (hw : ∀ Y, JetBd h (2*κ) Y (W Y) (w Y))
    (hρ : 0 ≤ ρ) (hr : CubeBound γ r) (hj : Measurable j) (hj' : ∀ ζ, ‖j ζ‖ ≤ ρ*r ζ)
    (D : Family (a*S.L)) (hc : D ⊆ objects _) (ho : Ok Adj D) (hd : D.Nonempty) :
    (∀ φ, twistedField a φ → Integrable (integrand S g m k V 1 D φ) γ ∧
      Integrable (integrand S g m k (selectAt i V W) (hitWeight i j) D φ) γ) ∧
    JetBd h κ (footprint a S.L D) (fun φ => contribution S g m k γ V 1 φ D)
      (δ * ∏ t ∈ D, fee p w t) ∧
    JetBd h κ (footprint a S.L D)
      (fun φ => contribution S g m k γ (selectAt i V W) (hitWeight i j) φ D)
      (δ^(D.card-1)*ρ * ∏ t ∈ D, fee p w t) := by
  have hq := mul_nonneg hδ.1.le hp
  have hdbl := double_strength hk hδ.1 hn hv
  have hj₀ (ζ) : ‖(1:ℂ)‖ ≤ 1*r ζ := by rw [norm_one,one_mul]; exact hr.lower ζ
  obtain ⟨hi₀,h₀⟩ := contribution_bound S g m k (D := D) (J := 1) he hh hk hq hb
    hγ hi hr hm hdbl (fun Y => mul_nonneg hδ.1.le (hn Y)) measurable_const zero_le_one
    hj₀ ho hf hc hd hp hn hδ.1.le (ordinary_cost hδ hp hn hd)
  obtain ⟨hi₁,h₁⟩ := contribution_bound S g m k (D := D) (J := hitWeight i j) he hh hk hq hb
    hγ hi hr (select_local i hm hl) (select_jet i hδ.1 hdbl hw) (anchorFee_nn i hδ.1 hn)
    (hit_meas i hj D) hρ (hit_le i hj' D) ho hf hc hd hp hn
    (mul_nonneg (pow_nonneg hδ.1.le _) hρ) (response_cost hδ hρ hp hn i ho hd)
  exact ⟨fun φ hφ => ⟨hi₀ φ hφ,hi₁ φ hφ⟩,h₀,h₁⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
