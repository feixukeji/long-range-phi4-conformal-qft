import ConformalPhi4.WardBulkSeparated

/-! A spanning input gets its distance factor at zero if no steps
remain, and on the next cover otherwise. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hx : y ∈ X)
  (hj : Located X j) (ht : mass j ≤ T)
  {w : Family A} {a t δ : ℝ} (hw : Volume.Input A (2*P.κ) X w)
  (hr : RealData (values w)) (ha : 0 ≤ a)
  (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
  (v : A.RealV) (hv : Anchored.size v.val ≤ t)
  (hd : δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ)

variable {q : ℝ} (hf : TestAt x R M f) (hr' : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
open MobileSource

include G ha hx in
lemma Context.span_terminal (n : ℕ) {z : Data A} (hz : AtMark A 0 (X ∪ {Δ₀}) z)
    (hv : RealData z) (hb : Volume.star A 0 0 z ≤ ENNReal.ofReal a)
    (hg : δ = 0 ∨ BlockGap X {Δ₀} δ) :
    |(terminal A g m n z).re| ≤ 4 * (2:ℝ)^(-δ/2) * a := by
  obtain ⟨u,hu,h₁⟩ := terminal_lift hz (mem_union_right _ (mem_singleton_self Δ₀)) hv ha hb
  have h₂ := weight_sum rfl u.val (by norm_num : (0:ℝ) ≤ 8) (eight P)
  let K := 4 * (2:ℝ)^(-δ/2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hc (Y : Finset Blk) :
      ‖z Y 0 * hole A g m n Y‖ ≤ K * weightAt 8 u.val Y := by
    by_cases hY : z Y 0 = 0
    · rw [hY,zero_mul,norm_zero]
      exact mul_nonneg hK (weight_nn (by norm_num) _ _)
    have hp := (anchored_zero u.val (show u.val.val Y 0 ≠ 0 from (hu Y).trans_ne hY)).1
    have hm : X ∪ {Δ₀} ⊆ Y := by_contra fun h => hY (hz.2.1 _ h _)
    have hd : δ ≤ (↑(0:ℕ):ℝ) + 2*Y.card + 2 := by
      rcases hg with rfl|hg
      · positivity
      obtain ⟨i,hi⟩ := hg y hx Δ₀ (mem_singleton_self _)
      have h' := polymer_diameter P.odd.pos hp (hm (mem_union_left _ hx))
        (hm (mem_union_right _ (mem_singleton_self Δ₀))) i
      linarith
    have h₃ : (2:ℝ)^Y.card ≤ K * 8^Y.card := by
      simpa only [pow_zero,div_one] using absorb_distance hd
    rw [norm_mul,mul_comm,weightAt,hu,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((G.links.input.bound n) _ hp.2).trans h₃) (norm_nonneg _)
  have hsum := h₂.1.mul_left K
  have h₃ := Summable.of_norm_bounded hsum hc
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm h₃.norm).trans
    ((h₃.norm.tsum_le_tsum hc hsum).trans ?_))
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h₂.2.trans ((star_le F.small u.val).trans h₁)) hK

include G hj ht hw hr ha hb hd in
theorem Context.span_step (n : ℕ)
    (hv : AtMark A 0 {Δ₀} (values w)) :
    ∃ v : A.RealV, v.val.val = shellImage A g m n j (values w) ∧
      Anchored.size v.val ≤ (2:ℝ)^(-δ/2) * (stepPrice U T * a) := by
  let V := oneMark A g m n j (values w)
  let z := shellImage A g m n j (values w)
  have h₀ : Volume.Input A (2*P.κ) {Δ₀} w :=
    ⟨Wick.single_poly _ rfl,hv,hw.2.2⟩
  have h₁ : AtMark A 1 (cover P.L {Δ₀}) V :=
    G.ready.source.at_mark F.critical h₀ (Joint.source_noise A.J.M hj.1 ht).1 n
  obtain ⟨h₂,h₃,_⟩ := weighted_step F.critical G.ready hj ht n hw
  have ho : AtMark A 1 (cover P.L X ∪ cover P.L {Δ₀}) V := by
    refine ⟨h₁.1,fun Y hn φ => ?_,h₁.2.2⟩
    by_cases hy : cover P.L X ⊆ Y
    · exact h₁.2.1 _ (fun h => hn (union_subset hy h)) φ
    exact h₂.2.1 _ hy φ
  have hg := PairPlan.distance (hw.1.1.1.image _) (h₀.1.1.1.image _) ho hd
    (by norm_num : (0:ℝ) ≤ 10) (fun X => fieldNorm A.S.rg.h P.κ (V X))
    (fun X h => by simp [h,fieldNorm])
  have hp := step_pos U T
  let c := (2:ℝ)^(-δ/2) * (stepPrice U T * a)
  have hc : Volume.large A 0 0 P.κ z ≤ ENNReal.ofReal c := by
    unfold z shellImage Volume.large c
    rw [rename_apply,relabelRemainder_globalFieldNorm P.odd.pos _ _ _
      (fun X _ => (h₁.2.2 X).fixed.smooth 0),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hp.le]
    exact hg.trans (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_left hb zero_le)) zero_le)
  have hn : 0 ≤ c := by unfold c; positivity
  have hx : Δ₀ ∈ nextRegion P.L {Δ₀} := by
    have h := next_mem P.L (mem_singleton_self Δ₀)
    rwa [parent_origin P] at h
  obtain ⟨v,he,hv,_⟩ := real_vector hn hn (relabel_support h₁) hx
    (oneMark_real F.critical hr n j).relabel hc ((PairPlan.mixed_le F.small _).trans hc)
  exact ⟨v,he,hv⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
