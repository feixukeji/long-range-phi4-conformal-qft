import ConformalQFT.TwistBringFirst
import ConformalQFT.TwistBringSplit
import ConformalQFT.TwistBringFamily

/-! Passing to connected sums. In the response the only terms without a
guaranteed factor `δ` are the singletons. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Cluster Polymer Extraction Reblock
open Volume (Adj children parent Activities Pol Local reg CubeBound along fluctCost At Supported)
open scoped ENNReal SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance meshPotential
attribute [local instance high] bringEq

variable {a : ℕ} [NeZero a] {h κ p δ ρ : ℝ}

lemma sum_with_tail {L : ℕ} [NeZero L] {w : Pol (a*L) ℝ}
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hn : ∀ Y, 0 ≤ w Y)
    (G : Sm → Family (a*L) → ℂ)
    (hz : ∀ D ⊆ objects (a*L), ¬ Ok Adj D → ∀ φ, G φ D = 0)
    (hj : ∀ D ⊆ objects (a*L), Ok Adj D → D.Nonempty →
      JetBd h κ (footprint a L D) (fun φ => G φ D)
        (δ^(D.card-1)*ρ * ∏ t ∈ D, fee p w t)) (X : Finset (Volume.Site a)) :
    let F := fun φ => Extraction.act Adj (cl (parent a L)) (objects _) (G φ) X
    JetBd h κ X F (ρ*fluctCost a L 12 p w X) ∧
    JetBd h κ X (fun φ => F φ - first (cl (parent a L)) (objects _) (G φ) X)
      (δ*ρ*fluctCost a L 12 p w X) := by
  have hw := fee_nn hp hn
  constructor
  · refine sum_bound (w := fee p w) hz fun D hc ho hd => JetBd.mono (hj D hc ho hd) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hρ (pow_le_one₀ hδ.1.le hδ.2)) (prod_nonneg fun t _ => hw t)
  refine tail_bound (mul_nonneg hδ.1.le hρ) hw hz fun D hc ho hd =>
    JetBd.mono (hj D hc ho (card_pos.mp (by omega))) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ.1.le hδ.2 (by omega)) hρ)
    (prod_nonneg fun t _ => hw t)

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (ha : Odd a)
    {W : Activities (a*S.L)} {w : Pol (a*S.L) ℝ} {i : Volume.Site (a*S.L)}
    {r : Sm → ℝ} {j : Sm → ℂ}

theorem sum_step (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h) (hk : 0 < κ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hp : 0 ≤ p)
    (hb : ∀ l, BMS.Order.jointNorm 10 h κ (fluctuationStrength S.L S.ε κ)
      (changeWeight S g m k l) ≤ ENNReal.ofReal (δ*p))
    (hγ : ∀ᵐ ζ ∂shell hs S k ha, twistedField (↑(a*S.L):ℝ) ζ)
    (hi : ∀ {X : Finset (Volume.Site a)} {Y}, Y ⊆ children S.L X →
      ∀ ψ, Integrable (fun ζ => jr S.L S.ε κ Y ψ ζ ^ 3) (shell hs S k ha) ∧
      (∫ ζ, jr S.L S.ε κ Y ψ ζ ^ 3 ∂shell hs S k ha) ≤ 2^Y.card * reg κ X ψ)
    (hf : ∀ {X : Finset (Volume.Site a)} {Y}, Y ⊆ children S.L X →
      ∀ {φ f : Sm}, twistedField a φ → Direction h X f →
      let F := along (Gain.freePart S g m k X Y) φ f
      ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^X.card)
    (hn : ∀ Y, 0 ≤ w Y)
    (hv : ∀ Y, JetBd h κ Y (torus hs S g m k (ha.mul S.odd) Y) (δ*w Y))
    (hl : Local W) (hsup : Supported W) (haW : At i W)
    (hw : ∀ Y, JetBd h (2*κ) Y (W Y) (w Y))
    (hρ : 0 ≤ ρ) (hr : CubeBound (shell hs S k ha) r) (hj : Measurable j)
    (hj' : ∀ ζ, ‖j ζ‖ ≤ ρ*r ζ) (X : Finset (Volume.Site a)) :
    let v := fluctCost a S.L 12 p w X
    JetBd h κ X (ordinary hs S g m k ha X) (δ*v) ∧
    JetBd h κ X (response hs S g m k ha j W X) (ρ*v) ∧
    JetBd h κ X (response hs S g m k ha j W X - direct hs S g m k ha j W X) (δ*ρ*v) := by
  let γ := shell hs S k ha
  let V := torus hs S g m k (ha.mul S.odd)
  let F := contribution S g m k γ V 1
  let G := contribution S g m k γ (selectAt i V W) (hitWeight i j)
  have hm := torus_local S g m k hs (ha.mul S.odd)
  have hD := family_bounds S g m k he hh hk hδ hp hb hγ hi hf hn hm hv i hl hw hρ hr hj hj'
  have hz := contribution_zero S g m k γ V 1
  have ho : JetBd h κ X (fun φ => Extraction.act Adj (cl (parent a S.L)) (objects _) (F φ) X)
      (δ*fluctCost a S.L 12 p w X) :=
    sum_bound (w := fee p w) hz fun D hc ok hd => (hD D hc ok hd).2.1
  obtain ⟨h₁,h₂⟩ := sum_with_tail hδ hρ hp hn G (contribution_zero S g m k γ _ _)
    (fun D hc ok hd => (hD D hc ok hd).2.2) X
  have heq (φ : Sm) (hφ : twistedField a φ) :
      Extraction.act Adj (cl (parent a S.L)) (objects _) (G φ) X =
        response hs S g m k ha j W X φ :=
    response_sum S g m k γ V haW j φ (fun D hc ok hd => (hD D hc ok hd).1 φ hφ) X
  refine ⟨ho.congr (fun φ _ => ordinary_sum S g m k γ V φ X),h₁.congr heq,h₂.congr ?_⟩
  intro φ hφ
  exact congrArg₂ (· - ·) (heq φ hφ) (first_direct S g m k V haW j φ hs ha hsup X)

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
