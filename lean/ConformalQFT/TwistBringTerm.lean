import ConformalQFT.TwistBringProduct
import ConformalQFT.TwistBringFree

/-! A compatible B9 summand, with an optional scalar weight inside its
integral. The external factor only sees the complement of `occ`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Cluster Polymer Extraction Reblock
open Volume (Adj children parent Activities Pol Local reg CubeBound along)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance meshPotential
attribute [local instance high] bringEq

variable {n a : ℕ} [NeZero a] (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ)
    {V : Activities (a*S.L)} {w u : Pol (a*S.L) ℝ}
    {h κ p q ρ T : ℝ} {γ : Measure Sm} {r : Sm → ℝ}

abbrev objects (n : ℕ) [NeZero n] : Family n := (polys univ).disjSum univ

abbrev fee (p : ℝ) (w : Pol n ℝ) : Finset (Volume.Site n) ⊕ Volume.Site n → ℝ :=
  Sum.elim (fun Y => 12^Y.card * w Y) (fun _ => 12*p)

lemma fee_nn {v : Pol n ℝ} (hp : 0 ≤ p) (hv : ∀ Y, 0 ≤ v Y) : ∀ i, 0 ≤ fee p v i
  | .inl Y => mul_nonneg (by positivity) (hv Y)
  | .inr _ => mul_nonneg (by norm_num) hp

abbrev footprint (a L : ℕ) [NeZero a] [NeZero L] (D : Family (a*L)) :=
  supp (cl (parent a L)) D

def integrand (V : Activities (a*S.L)) (J : Family (a*S.L) → Sm → ℂ)
    (D : Family (a*S.L)) (φ ζ : Sm) :=
  J D ζ * factors S g m k V D φ ζ

def contribution (γ : Measure Sm) (V : Activities (a*S.L)) (J : Family (a*S.L) → Sm → ℂ)
    (φ : Sm) (D : Family (a*S.L)) :=
  if Ok Adj D then
    (∫ ζ, integrand S g m k V J D φ ζ ∂γ) *
      Gain.freePart S g m k (footprint a S.L D) (occ D) φ
  else 0

lemma contribution_zero (γ : Measure Sm) (V : Activities (a*S.L)) (J : Family (a*S.L) → Sm → ℂ)
    (D : Family (a*S.L)) (_ : D ⊆ objects _) (hn : ¬ Ok Adj D) (φ : Sm) :
    contribution S g m k γ V J φ D = 0 := if_neg hn

variable (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h) (hk : 0 < κ)
    (hq : 0 ≤ q) (hb : ∀ l, BMS.Order.jointNorm 10 h κ (fluctuationStrength S.L S.ε κ)
      (changeWeight S g m k l) ≤ ENNReal.ofReal q)
    (hγ : ∀ᵐ ζ ∂γ, twistedField (↑(a*S.L):ℝ) ζ)
    (hi : ∀ {X : Finset (Volume.Site a)} {Y}, Y ⊆ children S.L X →
      ∀ ψ, Integrable (fun ζ => jr S.L S.ε κ Y ψ ζ ^ 3) γ ∧
      (∫ ζ, jr S.L S.ε κ Y ψ ζ ^ 3 ∂γ) ≤ 2^Y.card * reg κ X ψ)
    (hr : CubeBound γ r)
    {J : Family (a*S.L) → Sm → ℂ} {D : Family (a*S.L)}
    (hm : Local V) (hv : ∀ Y, JetBd h (2*κ) Y (V Y) (u Y)) (hu : ∀ Y, 0 ≤ u Y)
    (hj : Measurable (J D)) (hρ : 0 ≤ ρ) (hj' : ∀ ζ, ‖J D ζ‖ ≤ ρ*r ζ) (ho : Ok Adj D)
include he hh hk hq hb hγ hi hr hm hv hu hj hρ hj' ho

lemma weighted_average :
    let G := integrand S g m k V J D
    (∀ ψ, twistedField a ψ → Integrable (G ψ) γ) ∧
    JetBd h κ (footprint a S.L D) (fun ψ => ∫ ζ, G ψ ζ ∂γ)
      (((∏ Y ∈ D.toLeft, u Y) * q^D.toRight.card * ρ) * (3*2^(occ D).card)) := by
  have hc : occ D ⊆ children S.L (footprint a S.L D) :=
    fun _ hx => Volume.mem_child_chart.mpr (mem_supp_cl hx)
  have hn := mul_nonneg (prod_nonneg (s := D.toLeft) fun Y _ => hu Y) (pow_nonneg hq D.toRight.card)
  refine average hk hh hγ (hi hc) hr (integrand S g m k V J D)
    (fun φ => hj.mul (factors_meas S g m k hm D φ)) (mul_nonneg hn hρ) ?_
  intro φ hφ f hf ζ hz
  obtain ⟨hd,ht⟩ := occupied_product S g m k he hh hk hq hb hv hu ho hc φ hφ f hf ζ hz
  refine ⟨contDiff_const.mul hd,?_⟩
  unfold integrand
  rw [Jn_smul]
  exact (mul_le_mul (hj' ζ) ht (Jn_nonneg ..) ((norm_nonneg _).trans (hj' ζ))).trans_eq (by ring)

theorem contribution_bound
    (hf : ∀ {X : Finset (Volume.Site a)} {Y}, Y ⊆ children S.L X →
      ∀ {φ f : Sm}, twistedField a φ → Direction h X f →
      let F := along (Gain.freePart S g m k X Y) φ f
      ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^X.card)
    (hc : D ⊆ objects _) (hd : D.Nonempty) (hp : 0 ≤ p) (hn : ∀ Y, 0 ≤ w Y)
    (hT : 0 ≤ T)
    (hcst : (∏ Y ∈ D.toLeft, u Y) * q^D.toRight.card * ρ ≤
      (∏ Y ∈ D.toLeft, w Y) * p^D.toRight.card * T) :
    (∀ ψ, twistedField a ψ → Integrable (integrand S g m k V J D ψ) γ) ∧
    JetBd h κ (footprint a S.L D) (fun φ => contribution S g m k γ V J φ D)
      (T * ∏ t ∈ D, fee p w t) := by
  obtain ⟨h₁,h₂⟩ := weighted_average S g m k he hh hk hq hb hγ hi hr hm hv hu hj hρ hj' ho
  have h₃ : occ D ⊆ children S.L (footprint a S.L D) :=
    fun _ hx => Volume.mem_child_chart.mpr (mem_supp_cl hx)
  refine ⟨h₁,JetBd.mono ?_ (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcst (by positivity)) (by positivity))
    (Volume.marked_cost (parent a S.L) D hc hd hn hp hT))⟩
  intro φ hφ f hdir
  obtain ⟨hd₁,ht₁⟩ := h₂ φ hφ f hdir
  obtain ⟨hd₂,ht₂⟩ := hf h₃ hφ hdir
  simp only [contribution,if_pos ho]
  refine ⟨hd₁.mul hd₂,(Jn_mul_le hd₁ hd₂ 0).trans ?_⟩
  exact (mul_le_mul ht₁ ht₂ (Jn_nonneg ..) ((Jn_nonneg ..).trans ht₁)).trans_eq (mul_right_comm ..)

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
