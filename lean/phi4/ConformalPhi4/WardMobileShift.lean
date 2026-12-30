import ConformalPhi4.WardMobileBill

/-! Initial contact for a translated source. The output retains both
the full source region and the central block, even though their
union need not be a polymer. -/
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
variable {F} (G : Context F U)
    (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    {a : ℝ} (v : A.RealV) (ha : Spare v.val a)

def mobileInitial (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (x : R3) (f : Test) (v : A.RealV) :=
  translate A (offset A n f) (contact A g m n (boxAt x r) v.val.val)

def shiftSize (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) (x : R3) (a : ℝ) :=
  startPrice D P M r * (2:ℝ)^(-clearance P.L (2*(blocks r).card) x 0 / 2) * a

lemma shiftSize_nn (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) (x : R3) (ha : 0 ≤ a) :
    0 ≤ shiftSize D P M r x a := by
  have := start_pos D P M r
  unfold shiftSize; positivity

include F hf hr ha in
theorem initial_data (n : ℕ) :
    let z := mobileInitial A g m n r x f v
    let b := ENNReal.ofReal (shiftSize D P M r x a)
    RealData z ∧ AtMark A 0 {Δ₀} z ∧ Volume.large A 0 0 (2*P.κ) z ≤ b ∧
      ∃ u : Family A, values u = z ∧ Volume.Input A (2*P.κ) (boxAt x r) u := by
  intro z b
  have hd : clearance P.L (2*(blocks r).card) x 0 = 0 ∨
      BlockGap (boxAt x r) {Δ₀} (clearance P.L (2*(blocks r).card) x 0) := mobile_distance P x r 0
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  have hb := boxAt_poly P.odd.pos x r
  have h := contact_support F.critical hb F.small.1.1 n v.val
  have hh := contact_spare F.critical rfl hb F.small F.units hd ha n
  have hw : AtMark A 0 (boxAt x r ∪ {Δ₀}) z := shift_support h _
  have hm : Volume.large A 0 0 (2*P.κ) z ≤ b := by
    refine (move_large 0 h (fun _ hx => TestAt.regulator A n hf hr hx)).trans
      ((mul_le_mul_of_nonneg_left hh zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (show 0 ≤ shiftCost D P.κ M r from (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hf' : fillPrice P (boxAt x r) ≤ fillPrice P (blocks r) :=
      Fill.price_mono (one_le_pow₀ P.L1.le) zero_le_one (boxAt_card _ _)
    have hp : 0 < shiftCost D P.κ M r := Real.exp_pos _
    have ha' := ha.1
    unfold shiftSize startPrice
    rw [← mul_assoc,← mul_assoc]
    gcongr
  have h₁ : AtMark A 0 (boxAt x r) z :=
    ⟨hw.1,fun X hx => hw.2.1 X (fun h => hx (subset_union_left.trans h)),hw.2.2⟩
  exact ⟨fun X φ => contact_real (B₀ := boxAt x r) F.critical n (w := v.val.val) v.property X _,
    ⟨hw.1,fun X hx => hw.2.1 X (fun h => hx (subset_union_right.trans h)),hw.2.2⟩,
    hm,realize h₀ hb h₁ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)⟩

include G hf hr ht ha in
theorem Context.initial_step (n : ℕ) :
    let z := mobileInitial A g m n r x f v
    let b := shiftSize D P M r x a
    AtZero A z b ∧ ∃ u : A.RealV, u.val.val = shellImage A g m n (f ∘ euclid) z ∧
      Anchored.size u.val ≤ stepPrice U T * b := by
  intro z b
  obtain ⟨hz,hc,hd,w,hw,hinput⟩ := initial_data (F := F) hf hr v ha n
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  have hb := shiftSize_nn D P M r x ha.1
  have hs := (star_le_large A h₀ z _).trans hd
  refine ⟨terminal_lift hc (mem_singleton_self _) hz hb hs,?_⟩
  have hj := (hf.encloses hr).located hf.bounded.compact
  have hsmall : Volume.Input A (2*P.κ) {Δ₀} w := by
    rw [Volume.Input,hw]
    exact ⟨Wick.single_poly P.L rfl,hc,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs⟩
  have hm := G.ready.source.at_mark F.critical hsmall (Joint.source_noise A.J.M hj.1 ht).1 n
  rw [hw] at hm
  have hp : AtMark A 0 (nextRegion P.L {Δ₀}) (shellImage A g m n (f ∘ euclid) z) :=
    relabel_support hm
  have hx : Δ₀ ∈ nextRegion P.L {Δ₀} := by
    have h := next_mem P.L (mem_singleton_self Δ₀)
    rwa [parent_origin P] at h
  rw [← hw] at hz hd
  obtain ⟨u,hu,_,hsp⟩ := G.advance_at hj ht hinput hz hb hd n (next_mem P.L (base_mem x r))
  rw [hw] at hu
  unfold z at hp
  rw [← hu] at hp
  have hf' : Volume.large A 0 0 P.κ u.val.val ≤ ENNReal.ofReal (stepPrice U T * b) :=
    (Anchored.size_eq u.val).symm.trans_le (ENNReal.ofReal_le_ofReal hsp.size_le)
  obtain ⟨q,hq,hq',_⟩ := real_vector hsp.1 hsp.1 hp hx u.property hf'
    ((PairPlan.mixed_le F.small _).trans hf')
  exact ⟨q,hq.trans hu,hq'⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
