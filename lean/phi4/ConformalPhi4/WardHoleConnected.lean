import ConformalPhi4.WardHoleUnit

/-! Connected two-hole coefficient with displacement from the two
anchors paid for by the unused polymer weights. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)

include H hε hl in
lemma separated_bound (k : ℕ) (hy : Level Y) (hx : Level X) :
    ‖separatedWeight A g m k Y X‖ ≤ 2^Y.card * 2^X.card := by
  unfold separatedWeight
  split
  · rw [← pow_add]
    exact (hole_bounds H hε hl k (level_union hy hx)).1.trans
      (pow_le_pow_right₀ one_le_two (card_union_le _ _))
  · rw [norm_zero]; positivity

lemma absorb_distance {n a : ℕ} (hd : d ≤ (a:ℝ) + 2*n + 2) :
    (2:ℝ)^n / 2^a ≤ 4 * 2^(-d/2) * 8^n := by
  rw [show (4:ℝ) = 2^2 by norm_num,show (8:ℝ) = 2^3 by norm_num,← pow_mul,
    ← Real.rpow_natCast (2:ℝ) n,← Real.rpow_natCast (2:ℝ) a,← Real.rpow_natCast (2:ℝ) 2,
    ← Real.rpow_natCast (2:ℝ) (3*n),← Real.rpow_sub (by norm_num : (0:ℝ)<2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) n]

lemma gap_inside {L : ℕ} (hL : 1 ≤ L) (hp : IsPoly L 0 X) (hq : IsPoly L 0 Y)
    (hx : x ∈ X) (hy : y ∈ Y) (hd : BlockGap {x} {y} d) :
    BlockGap Y X (d - 2*(X.card + Y.card : ℝ)) := by
  obtain ⟨i,hi⟩ := hd x (mem_singleton_self _) y (mem_singleton_self _)
  intro b hb a ha
  refine ⟨i,?_⟩
  have h₁ := polymer_diameter hL hp hx ha i
  have h₂ := polymer_diameter hL hq hb hy i
  have h₃ := abs_sub_le (x.pos i:ℝ) (a.pos i) (y.pos i)
  have h₄ := abs_sub_le (a.pos i:ℝ) (b.pos i) (y.pos i)
  rw [abs_sub_comm (b.pos i:ℝ) (a.pos i:ℝ)]
  linarith

lemma gap_nonapart {L : ℕ} (hL : 1 ≤ L) (hp : IsPoly L 0 X) (hq : IsPoly L 0 Y)
    (hd : BlockGap Y X d) (ha : ¬ Apart (Tch L) Y X) : d ≤ 0 := by
  unfold Apart at ha
  push Not at ha
  obtain ⟨b,hb,a,ha,h⟩ := ha
  obtain ⟨i,hi⟩ := hd b hb a ha
  have ht : |(b.pos i:ℝ) - a.pos i| ≤ 1 := by
    rw [show a = ⟨0,a.pos⟩ from Blk.ext (hp.2 a ha) rfl,
      show b = ⟨0,b.pos⟩ from Blk.ext (hq.2 b hb) rfl] at h
    exact_mod_cast (tch_same hL 0 _ _).mp h i
  linarith

include H hε hl in
theorem connected_weight (k : ℕ) (hp : IsPoly P.L 0 X) (hq : IsPoly P.L 0 Y)
    (hx : x ∈ X) (hy : y ∈ Y) (hd : d = 0 ∨ BlockGap {x} {y} d) :
    let w := hole A g m k
    ‖separatedWeight A g m k Y X - w Y * w X‖ ≤
      4 * (2:ℝ)^(-d/2) * (8^Y.card * 8^X.card) := by
  intro w
  let n := Y.card + X.card
  have ht : BlockGap Y X (d - 2*(n:ℝ)) ∨ d = 0 := by
    rcases hd with rfl|hd
    · exact Or.inr rfl
    left
    rw [show (n:ℝ) = X.card + (Y.card:ℝ) by unfold n; rw [Nat.cast_add,add_comm]]
    exact gap_inside P.odd.pos hp hq hx hy hd
  rw [← pow_add]
  by_cases h : Apart (Tch P.L) Y X
  swap
  · have hg : d ≤ (0:ℕ) + 2*(n:ℝ) + 2 := by
      rcases ht with ht|rfl
      · have := gap_nonapart P.odd.pos hp hq ht h; push_cast; linarith
      · positivity
    rw [separatedWeight,if_neg h,zero_sub,norm_neg,norm_mul]
    refine (mul_le_mul (hole_bounds H hε hl k hq.2).1 (hole_bounds H hε hl k hp.2).1
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    simpa only [pow_zero,div_one] using absorb_distance (a := 0) hg
  let a := ⌊d - 2*(n:ℝ) - 1⌋₊
  have hg : a = 0 ∨ BlockGap Y X (a+1:ℝ) := by
    by_cases ha : d - 2*(n:ℝ) - 1 < 0
    · exact Or.inl (Nat.floor_of_nonpos ha.le)
    have ha' : (a:ℝ) ≤ d - 2*(n:ℝ) - 1 := Nat.floor_le (le_of_not_gt ha)
    rcases ht with ht|rfl
    · right
      intro b hb c hc
      obtain ⟨i,hi⟩ := ht b hb c hc
      exact ⟨i,by linarith⟩
    · linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) a]
  have he := hole_pair H hε hl k hq.2 hp.2 (disjoint_left.mpr fun i hi hi' => h i hi i hi' (tch_refl P.odd.pos i)) hg
  have hv := (abs_nonneg _).trans (site_cost H hε k)
  have hd' : (2 / Real.log 2)*(6*unitStar P ε) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [hε.2.2]
  rw [separatedWeight,if_pos h]
  refine he.trans (le_trans ?_ (absorb_distance (a := a) (n := n) (by
    have ha : d - 2*(n:ℝ) - 1 < a+1 := Nat.lt_floor_add_one _
    linarith)))
  rw [← mul_div_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hd') (by positivity)

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
