import ConformalPhi4.Limit.TwoHoles

/-! 固定深度的标记估计。合并后仅保留第一锚区，足以传递外源。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ H C R T U c d : ℝ} {A : D.Dynamics P ε} {B B' : Finset Blk}
  {j : E3 → ℝ} {w v : Data A}

structure Ready (A : D.Dynamics P ε) (B : Finset Blk) (w : Data A) (T : ℝ) : Prop where
  nn : 0 ≤ T
  poly : IsPoly P.L 0 B
  atMark : AtMark A 0 B w
  size : large A 0 0 P.κ w ≤ ENNReal.ofReal T

lemma Ready.input (h : Ready A B w T) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) :
    ∃ k : Family A, values k = w ∧ Volume.Input A P.κ B k := by
  let k : Family A := fun X => (h.atMark.2.2 X).choose
  have hk : values k = w := funext fun X => (h.atMark.2.2 X).choose_spec
  refine ⟨k,hk,?_⟩
  unfold Volume.Input
  rw [hk]
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.size
  exact ⟨h.poly,h.atMark,hn,ne_top_of_le_ne_top hn (star_le_large A hs w _)⟩

lemma Ready.zeroSize (h : Ready A B w T) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) :
    Volume.star A 0 0 w ≤ ENNReal.ofReal T :=
  (star_le_large A hs w _).trans h.size

lemma Ready.run (h : Ready A B w T) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (src : SourceEstimate D P ε R H) (sh : ShiftEstimate D P ε C)
    (hc : A.Critical g μ) (hj : Located B j) (ht : mass j ≤ R)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (n i : ℕ) :
    Ready A (regionAt P.L B i) (propagate A g μ n j w i) ((H*R+C)^i*T) := by
  obtain ⟨k,rfl,hk⟩ := h.input hs
  by_cases hi : i = 0
  · subst i; simpa [regionAt,propagate] using h
  obtain ⟨u,hu,hw⟩ := propagate_input src sh hc n hk.enlarged hj ht i
  have h₁ := finite_steps src sh hc n hk.enlarged hj ht hH hC i
  rw [if_neg hi] at hw h₁
  rw [Volume.Input,hu] at hw
  have hR : 0 ≤ R := (integral_nonneg fun _ => abs_nonneg _).trans ht
  have hn : 0 ≤ H*R+C := by positivity
  refine ⟨mul_nonneg (pow_nonneg hn i) h.nn,hw.1,hw.2.1,?_⟩
  rw [ENNReal.ofReal_mul (pow_nonneg hn _),ENNReal.ofReal_pow hn]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    ((large_anti (by linarith [P.κp] : P.κ ≤ 2*P.κ) A 0 _).trans h.size) zero_le)

def joinedMark (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (j : E3 → ℝ) (w v : Data A) :=
  relabelRemainder P.L 0 1 (merge A g μ i j w v)

theorem Ready.join (h : Ready A B w T) (h' : Ready A B' v U)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hm : MergeEstimate D P ε 0 R c) (hC : 0 ≤ c)
    (hc : A.Critical g μ) (hj : Located B j) (ht : mass j ≤ R)
    (hap : Apart (Tch P.L) B B') (hd : 0 ≤ d) (hgap : BlockGap (cover P.L B) (cover P.L B') d)
    (i : ℕ) :
    Ready A (nextRegion P.L B) (joinedMark A g μ i j w v) (c*2^(-d/2)*T*U) := by
  obtain ⟨k,rfl,hk⟩ := h.input hs
  obtain ⟨l,rfl,hl⟩ := h'.input hs
  obtain ⟨hw,hj'⟩ := hm A g μ hc i B B' k l hk hl hap j hj ht
  let z := merge A g μ i j (values k) (values l)
  have ht' := h.nn
  have hu' := h'.nn
  have hb : large A 1 0 P.κ z ≤ ENNReal.ofReal (c*2^(-d/2)*T*U) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c*2^(-d/2)*T),
      ENNReal.ofReal_mul (by positivity : 0 ≤ c*2^(-d/2))]
    exact (hj' d hd (.inr hgap)).1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left h.size zero_le) h'.size zero_le zero_le)
  have ha : AtMark A 1 (cover P.L B) z :=
    ⟨hw.1,fun X hx => hw.2.1 X (fun H => hx (subset_union_left.trans H)),hw.2.2⟩
  have hfin : FiniteAt A 1 P.κ z := by
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
    have H : mixed A 0 P.κ (values l) ≠ ⊤ := (max_lt_iff.mpr
      ⟨lt_top_iff_ne_top.mpr hl.2.2.2,
        lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl.2.2.1)⟩).ne
    exact ⟨hf,ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.2.2.1) H)
      ((le_max_left _ _).trans (hj' d hd (.inr hgap)).2)⟩
  obtain ⟨u,hu,he⟩ := ha.relabel h.poly hfin
  rw [Volume.Input,he] at hu
  refine ⟨by positivity,hu.1,hu.2.1,?_⟩
  have hr (X) (_ : IsPoly P.L 1 X) : ContDiff ℝ 9 (z X) := by
    obtain ⟨F,hF⟩ := ha.2.2 X
    rw [← hF]; exact F.smooth
  unfold joinedMark large
  rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hr]
  exact hb

lemma mass_at (A : D.Dynamics P ε) (h : mass j ≤ R) (i : ℕ) :
    mass (sourceAt P.L (scalingDimension ε) j i) ≤ R := by
  rw [sourceAt_mass P.odd.pos]
  have p := budget A le_rfl
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _)
    (pow_le_one₀ p.pos.le p.sl.le)).trans h

end
end ConformalPhi4.Limit
