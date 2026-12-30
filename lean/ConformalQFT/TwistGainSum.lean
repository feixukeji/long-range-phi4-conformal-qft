import ConformalQFT.TwistGainEstimate

/-! Sum over parent fibres. Each fine polymer contributes to exactly one
coarse entry, so the total cost uses no factor depending on the volume. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities Supported At Pol)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
attribute [local instance high] siteEq
attribute [local irreducible] System.run Shell.covariance meshPotential

variable {a L : ℕ} [NeZero a] [NeZero L]

def cost (a L : ℕ) [NeZero a] [NeZero L] (w : Pol (a*L) ℝ) (X : Finset (Volume.Site a)) :=
  ∑ Y ∈ fibre a L X, pay L Y.card X.card (w Y)

lemma cost_sum (w : Pol (a*L) ℝ) :
    (∑ X, ((L:ℝ)^5)^X.card * cost a L w X) =
      (∑ Y, ((L:ℝ)^5)^Y.card * w Y) / 8 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [sum_div,← sum_fiberwise univ (parents a L) (fun Y => ((L:ℝ)^5)^Y.card*w Y/8)]
  refine sum_congr rfl fun X _ => ?_
  rw [cost,Finset.mul_sum]
  exact sum_congr rfl fun Y _ => mul_div_cancel₀ _ (by positivity)

variable {S : System} [NeZero S.L] {g m x A b : ℝ} {k : ℕ}
    {W : Activities (a*S.L)} {w : Pol (a*S.L) ℝ} {hA : 1 ≤ A} (P : Params hA S x g m k)
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)

include P in
theorem total (ha : Odd a) (hl : 180 ≤ S.L) (hgap : 8*(16:ℝ)^9 ≤ (S.L:ℝ)^5)
    (hc : 4*(S.L:ℝ)^(1-2*scalingDimension S.ε) ≤ 1/2) (hr : 2*rate S ≤ 1)
    (ht : rate S*(5 + fee P.kap / S.c) ≤ 1/256)
    (hw : Supported W) (h0 : At 0 W) (hn : ∀ Y, 0 ≤ w Y)
    (hb : (∑ Y, ((S.L:ℝ)^5)^Y.card*w Y) ≤ b)
    (hu : ∀ Y, NineBound (rad S x) (4*S.κ) Y (avg (shell hs S k ha) (W Y))
      (w Y * 2^Y.card)) :
    ‖projectValue hs S k ha W‖ ≤ b ∧
      JetMass S.L (2*rad S x) S.κ
        (principal hs S g m k ha W - projectValue hs S k ha W • principalUnit S g m k a)
        (b/8) := by
  constructor
  · rw [project_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun Y _ => ?_).trans hb)
    have hL : (2:ℝ) ≤ S.L := by exact_mod_cast (show 2 ≤ S.L by omega)
    have h2 : (2:ℝ) ≤ (S.L:ℝ)^5 :=
      hL.trans (le_self_pow₀ (one_le_two.trans hL) (by decide))
    refine (coeff_norm Y _ _).trans (((hu Y).at_zero P.pos.le).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h2 _) (hn _)
  refine ⟨cost a S.L w,fun X => sum_nonneg fun Y _ => pay_nn _ _ _ (hn Y),
    (cost_sum w).trans_le (div_le_div_of_nonneg_right hb (by norm_num)),fun X => ?_⟩
  have he := funext (split hs hl hw h0 g m k ha X)
  rw [he]
  refine NineBound.sum (fibre a S.L X) (u := piece (shell hs S k ha) S g m k W)
    (B := fun Y => pay S.L Y.card X.card (w Y)) fun Y hy => ?_
  have h := piece_bound P hl hgap hc hr ht hw h0 (hn Y) (hu Y)
  have hx : parents a S.L Y = X := (mem_filter.mp hy).2
  rwa [hx] at h

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
