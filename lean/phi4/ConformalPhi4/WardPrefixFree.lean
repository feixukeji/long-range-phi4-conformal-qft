import ConformalPhi4.WardPrefixLaws

/-! The source retains the entire moving box and has weight one
immediately after a step, including the first shifted step. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
open BoxStep
variable {l : ℕ} {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (hε : EndPoint.Small P ε) (hl : Limits A g m) (hy : y.lev = 0)
variable {B₀ : Finset Blk} {w : Family A} {a b d : ℝ}
    (hw : Volume.Input A (2*P.κ) B₀ w)
    (hr : RealData (values w)) (ha : 0 ≤ a)
    (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
    (hp : Located B₀ j)
    (laws : PrefixLaws A g m)

def advance (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Data A) :=
  toFineLayer P.L (oneMark A g m n j w)

include F hu ht hw hr ha hb hp in
theorem advance_bound (n : ℕ) (hx : Δ₀ ∈ nextRegion P.L B₀) :
    ∃ u : A.RealV, u.val.val = advance A g m n j (values w) ∧
      AtMark A 0 (nextRegion P.L B₀) u.val.val ∧ Spare u.val (stepPrice U T * a) := by
  let V := advance A g m n j (values w)
  have hm : RealData V := (oneMark_real F.critical hr n j).relabel
  obtain ⟨hv,hf,_⟩ := weighted_step F.critical hu hp ht n hw
  have hs : AtMark A 0 (nextRegion P.L B₀) V := relabel_support hv
  have ht' := step_pos U T
  have h₁ : Volume.large A 0 1 P.κ V ≤ ENNReal.ofReal (stepPrice U T * a) := by
    unfold V advance
    rw [rename_apply,ENNReal.ofReal_mul ht'.le]
    unfold Volume.large
    rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (fun X _ => (hv.2.2 X).fixed.smooth 0)]
    exact (polymerNorm_weight_mono (by norm_num : (1:ℝ) ≤ 11) _).trans
      (hf.trans (mul_le_mul_of_nonneg_left hb zero_le))
  have h₂ : Volume.large A 0 0 P.κ V ≤ ENNReal.ofReal (stepPrice U T * a) :=
    (polymerNorm_weight_mono (L := P.L) (i := 0) (by norm_num : (0:ℝ) ≤ 1)
      (fun X => fieldNorm A.S.rg.h P.κ (V X))).trans h₁
  have hn := mul_nonneg ht'.le ha
  obtain ⟨z,hz,_⟩ := real_vector hn hn hs hx hm h₂ ((PairPlan.mixed_le hu.mode V).trans h₂)
  exact ⟨z,hz,hz.symm ▸ hs,hn,by rw [hz]; exact h₁⟩

lemma contact_covers (k : ℕ) {v : Data A} (h : AtMark A 0 B₀ v) {X : Finset Blk}
    (hx : ¬B₀ ⊆ X) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    contact A g m k {y} v X φ = 0 := by
  rw [contact,Fill.join_eq subset_rfl,Fill.joinAt]
  refine sum_eq_zero fun Y hY => ?_
  have hy : ¬ B₀ ⊆ Y := fun h => hx (h.trans (mem_powerset.mp hY))
  rw [BMS.Unit.eval,dif_pos (mem_powerset.mp hY),h.2.1 _ hy]
  simp

include F hy in
lemma contact_input {v : A.RealV} (k : ℕ) (hv : AtMark A 0 B₀ v.val.val) :
    AtMark A 0 B₀ (contact A g m k {y} v.val.val) := by
  have hs := contact_support F.critical (Wick.single_poly P.L hy) F.small.1.1 k v.val
  exact ⟨hs.1,fun X hX => contact_covers k hv hX,hs.2.2⟩

lemma input_of_mark {v : A.RealV} (hB : IsPoly P.L 0 B₀) (hv : AtMark A 0 B₀ v.val.val) :
    ∃ u : Family A, values u = v.val.val ∧ Volume.Input A P.κ B₀ u := by
  refine ⟨A.representative v.val,rep_eq _,?_⟩
  have he : values (A.representative v.val) = v.val.val := rep_eq _
  rw [Volume.Input,he]
  exact ⟨hB,hv,(Anchored.spec _).field,(Anchored.spec _).star⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
