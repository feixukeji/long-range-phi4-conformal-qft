import ConformalQFT.MeshFamily
import ConformalQFT.MeshOccupationSum
import ConformalQFT.MeshRegular

/-! Mesh reblocking bounds and regularity for arbitrary admissible
double activities. The threshold for the regulator does not depend on
the blocking factor or on the depth. -/
namespace ConformalQFT.Lattice.Mesh.Occupation
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Polymer Reblock Extraction Cluster ActBound Joint
open BMS.Order.Fluct BMS.Order.Interpolation BMS.Order.StepReg
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform
open private strength_eq from ConformalQFT.MeshAverage
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
attribute [local irreducible] Dg

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)

include hr hB hF in
theorem blocked_estimate {σ : ℕ} (hσ : 2 ≤ σ) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Set.Ioc 0 κ₀, ∀ κ' ∈ Set.Ioc 0 κ,
    ∀ {L : ℕ} (ho : Odd L), 180 ≤ L → ∀ ε : ℝ, ∀ he : ε ∈ Set.Ioc (0:ℝ) (1/5),
      (L:ℝ)^ε ≤ 2 → ∀ k n : ℕ, ∀ h : ℝ, 0 < h →
    ∀ (U : ∀ X, BMS.Order.DoubleActivity n σ hσ X)
      (V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l}),
    let α := fluctuationStrength L ε κ'
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Admissible L h κ α U V → ∀ {M : ℕ}, Odd M → ∀ (g m : ℂ) (c : ℝ),
    let S := blocked M ho ε μ g m c U V
    (∀ Z, Reg n (S Z)) ∧ SupportedOnPolymers L 1 S ∧
    ∀ (star : Bool) {p r d b t A J : ℝ}, buffer p ^ 9 ≤ (L:ℝ) → Width n J d b r t →
      (L:ℝ)^2 * (A*d^(2-1/6:ℝ)) ≤ d → InCouplingRange A d (1/6) g m → |c| ≤ J →
      total star L r κ α U V ≤ ENNReal.ofReal ((Dg L:ℝ) * BMS.Order.Fluct.fee L p)⁻¹ →
      polymerNorm L 1 p (fun Z => output star n r κ (S Z)) ≤
        ENNReal.ofReal (((n:ℝ)+1) * BMS.Order.Fluct.fee L p) * total star L r κ α U V := by
  have H₀ := family_bound hs hr hB hF hn (hσ := hσ) hσ' hu
  obtain ⟨ρ,hρ,hreg⟩ := mesh_regulator hs hr hB hF hn hσ hu
  refine ⟨min H₀.choose (ρ/3),lt_min H₀.choose_spec.1 (by positivity),?_⟩
  intro κ hk κ' hk' L ho hl ε he hL k n h hh U V α μ H M hM g m c S
  have hκ := hk.1
  have hk₀ : κ ∈ Set.Ioc 0 H₀.choose := ⟨hκ,hk.2.trans (min_le_left _ _)⟩
  have hk₁ : 3*κ ≤ ρ := by linarith [hk.2.trans (min_le_right _ _)]
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [he.2]
  refine ⟨?_,fun Z hz φ => by simp only [S,blocked,if_neg hz],?_⟩
  · intro Z
    by_cases hz : IsPoly L 1 Z
    swap
    · unfold S blocked
      simp only [if_neg hz]
      exact Reg.const _
    unfold S blocked
    simp only [if_pos hz]
    refine Reg.sum _ fun T ht => ?_
    by_cases hc : Ok (Tch L) T
    swap
    · unfold term
      simp only [wgt,if_neg hc]
      exact Reg.const _
    have heq : Extraction.supp (cl (up (L := L))) T = Z := (mem_filter.mp ht).2
    have hy : ∀ x ∈ occ T, x.lev = 0 := fun x hx =>
      Nat.succ.inj (hz.2 _ (show up (L := L) x ∈ Z from heq ▸ mem_supp_cl hx))
    have hi : Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ (occ T) ζ)) μ := by
      rw [show α = _ from strength_eq L ε κ']
      exact (hreg _ (power_interval he) L hl' k 0 (occ T) hy (3*κ) ⟨by positivity,hk₁⟩ κ'
        ⟨hk'.1,by linarith [hk'.2]⟩ 0).2.1
    rw [term_eq ho hM hz heq hc]
    refine ((sample_average ho hc hσ' hh hκ H hy hi).shrink ho hd _).mul ?_
    exact (Mesh.potential_reg n (hM.mul ho) hσ' _ _ _ _).neg.exp
  · intro star p r d b t A J hp W hm hgm hc hsmall
    exact Occupation.global_sum ho hl hp U V H (term M ho ε μ g m c U V)
      (fun _ hz _ hi hf =>
        Occupation.term_bound hs hr hB hF hn hσ' hu hk₀ hk' ho hM hl he k hL W hh hm hgm hc H hz hi hf)
      hsmall

end
end ConformalQFT.Lattice.Mesh.Occupation
