import ConformalPhi4.Limit.Forward

/-! 固定 M 步的双标记式。只计指数距离，前因子允许依赖于 M。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ H C R T U c d K : ℝ} {A : D.Dynamics P ε} {B B' X : Finset Blk}
  {j : E3 → ℝ} {w v : Data A} {M : ℕ}

lemma offset_empty (A : D.Dynamics P ε) (f : Test) : offset A 0 f = 0 := by
  ext x
  have h := H_shift D (dim_lower A) P.L1.le 0 f x
  simp [DCutoff.P,Cov141.PU] at h
  exact h

lemma move_zero (A : D.Dynamics P ε) (w : Data A) : move A 0 w = w := by
  funext X φ; simp [move]

lemma propagate_zero (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (j : E3 → ℝ) (m : ℕ) :
    propagate A g μ n j 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ i ih =>
    have he (u : E3 → ℝ) : oneMark A g μ (n+i) u 0 = 0 := by
      unfold oneMark
      have h1 : corner A g μ (n+i) u 0 0 1 0 = corner A g μ (n+i) u 0 0 0 0 := by
        funext Z φ
        simp only [corner,Pi.zero_apply,mul_zero,add_zero]
      rw [h1,sub_self]
    rw [propagate,ih,he]
    funext X φ; simp [relabelRemainder]

lemma contact_empty (hap : Apart (Tch P.L) X B) (hv : ∀ Y, Y ≠ X → ∀ φ, v Y φ = 0) :
    contact A g μ 0 B v = 0 := by
  funext Y φ
  apply sum_eq_zero
  intro U _
  apply mul_eq_zero_of_left
  dsimp only
  split
  · rfl
  rename_i he
  have hn : U ≠ X := fun h => he (h.symm ▸ hap)
  unfold readAt
  split
  · exact hv _ hn _
  · rfl

lemma real_hole (hc : A.Critical g μ) (ht : Terminal A g μ C M)
    (hx : Layer X) : conj (hole A g μ M X) = hole A g μ M X := by
  have hr : RealInput P.L 0 (A.input g μ M) := A.S.rg.real_input _
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  have he (Y) : conj (potentialAt A g μ M Y 0) = potentialAt A g μ M Y 0 :=
    potential_conj hg hm _ _
  have hv (q) : conj (boxRatio A g μ M X q 0) = boxRatio A g μ M X q 0 := by
    simp [boxRatio,Ins.gOut,← Complex.exp_conj,he,real_bulk hc M _ _]
  exact tendsto_nhds_unique ((continuous_star.continuousAt.tendsto.comp (ht.limit _ hx)).congr
    (fun q => hv q)) (ht.limit _ hx)

lemma real_terminal (hc : A.Critical g μ) (ht : Terminal A g μ C M)
    (hw : AtMark A 0 B w) (hr : RealMark A w) :
    (terminal A g μ M w).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [terminal,Complex.conj_tsum]
  refine tsum_congr fun X => ?_
  by_cases hx : IsPoly P.L 0 X
  · rw [map_mul,hr,real_hole hc ht hx.2]
  simp [hw.1 _ hx]

def jointStep (A : D.Dynamics P ε) (g μ : ℝ) (M : ℕ) (j : E3 → ℝ)
    (w v : Data A) (i : ℕ) :=
  let j' := sourceAt P.L (scalingDimension ε) j
  let u := propagate A g μ 0 j w
  let u' := propagate A g μ 0 0 v
  terminal A g μ M (propagate A g μ (i+1) (j' (i+1))
    (joinedMark A g μ i (j' i) (u i) (u' i)) (M-i-1))

def both (A : D.Dynamics P ε) (g μ : ℝ) (M : ℕ) (j : E3 → ℝ) (w v : Data A) :=
  separate A g μ M (propagate A g μ 0 j w M) (propagate A g μ 0 0 v M) +
    ∑ i ∈ range M, jointStep A g μ M j w v i

def joinPrice (a c T U : ℝ) (M i : ℕ) :=
  a^(M-i-1)*(c*(a^i*T)*(a^i*U))

lemma join_price (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (src : SourceEstimate D P ε R H) (sh : ShiftEstimate D P ε C)
    (hm : MergeEstimate D P ε 0 R c) (hc : A.Critical g μ) (ht : Terminal A g μ K M)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc' : 0 ≤ c) (hw : Ready A B w T)
    (hv : Ready A B' v U) (hj : Located B j) (hR : mass j ≤ R)
    (hd : 1 ≤ d) (hgap : BlockGap B B' ((3*P.L:ℝ)^M*d)) (i : ℕ) (hi : i < M) :
    ‖jointStep A g μ M j w v i‖ ≤ joinPrice (H*R+C) c T U M i * (2:ℝ)^(-d/2) := by
  have hr : 0 ≤ R := (integral_nonneg fun _ => abs_nonneg _).trans hR
  have hw' := hw.run hs src sh hc hj hR hH hC 0 i
  have hv' := hv.run hs src sh hc (located_zero _) (by simpa [mass] using hr) hH hC 0 i
  have hg := region_separation P.odd hgap hd hi.le
  have h₁ := hw'.join hv' hs hm hc' hc (hj.iterate P.odd _ i) (mass_at A hR i)
    (apart_gap P.odd.pos hw'.poly.2 hv'.poly.2 (zero_lt_one.trans_le hd) hg)
    (zero_le_one.trans hd) (region_cover_gap P.odd hgap hd hi) i
  have hl := hj.iterate P.odd (scalingDimension ε) (i+1)
  rw [regionAt_succ] at hl
  have h₂ := h₁.run hs src sh hc hl (mass_at A hR (i+1)) hH hC (i+1) (M-i-1)
  exact (ht.evaluate h₂.poly h₂.atMark h₂.nn (h₂.zeroSize hs)).2.trans_eq (by unfold joinPrice; ring)

end
end ConformalPhi4.Limit
