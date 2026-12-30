import ConformalPhi4.WardTransfer

/-! Reblocking a single anchored input. The loss for small sets is numerical.
On larger sets we retain an extra fourth power of L. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}

def markFibre (L : ℕ) (y : Blk) (Z : Finset Blk) :=
  (kids L Z).powerset.filter (fun X => y ∈ X ∧ X.image (up (L := L)) = Z)

def legalFibre (L : ℕ) (y : Blk) (Z : Finset Blk) :=
  (markFibre L y Z).filter (IsPoly L 0)

lemma root_sum (a : Finset Blk → ℝ≥0∞) (S : Finset (Finset Blk))
    (hs : ∀ X ∈ S, IsPoly L 0 X ∧ y ∈ X) :
    ∑ X ∈ S, polymerWeight L 0 X * a X ≤ polymerNorm L 0 0 a := by
  rcases S.eq_empty_or_nonempty with rfl|⟨X,hX⟩
  · simp
  have hy := (hs X hX).1.2 y (hs X hX).2
  let I := {X : Finset Blk // IsPoly L 0 X ∧ y ∈ X}
  let f (X : I) := polymerWeight L 0 X.val * a X.val
  let g : S → I := fun t => ⟨t.val,hs _ t.property⟩
  have h := ENNReal.sum_le_tsum (f := f) (S.attach.image g)
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun z : I => z.val) he)
  rw [sum_image (fun _ _ _ _ he => hg he)] at h
  rw [← sum_attach]
  exact h.trans (le_iSup (fun x : {x : Blk // x.lev = 0} =>
    ∑' X : {X : Finset Blk // IsPoly L 0 X ∧ x.val ∈ X}, polymerWeight L 0 X.val * a X.val)
    ⟨y,hy⟩)

theorem cover_sum {a b : Finset Blk → ℝ≥0∞} {c : ℝ≥0∞}
    (hb : ∀ Z, IsPoly L 1 Z → polymerWeight L p Z * b Z ≤
      c * ∑ X ∈ legalFibre L y Z, polymerWeight L 0 X * a X) :
    polymerNorm L 1 p b ≤ c * polymerNorm L 0 0 a := by
  refine iSup_le fun z => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let F := fun Z : {Z : Finset Blk // IsPoly L 1 Z ∧ z.val ∈ Z} => legalFibre L y Z.val
  have hf (Z) (X) (hx : X ∈ F Z) := (mem_filter.mp (mem_filter.mp hx).1).2
  have hd : (↑S : Set _).PairwiseDisjoint F := by
    intro U _ V _ hn
    exact disjoint_left.mpr fun {X} h k =>
      hn (Subtype.ext ((hf U X h).2.symm.trans (hf V X k).2))
  refine (sum_le_sum fun Z _ => hb Z.val Z.property.1).trans ?_
  rw [← mul_sum,← sum_biUnion hd]
  refine mul_le_mul_of_nonneg_left (root_sum (y := y) a _ ?_) zero_le
  intro X hx
  obtain ⟨Z,_,hZ⟩ := mem_biUnion.mp hx
  exact ⟨(mem_filter.mp hZ).2,(hf Z X hZ).1⟩

private lemma cover_num {n m : ℕ} (hl : (4096:ℝ)^9 ≤ L)
    (hg : 9*m ≤ 8*n) (hn : 9 ≤ n) :
    (2:ℝ)^(10*m)*(L:ℝ)^(5*m)*(2^n*2^m)*L^4 ≤ (L:ℝ)^(5*n) := by
  have hl' : 1 ≤ (L:ℝ) := by linarith
  have hc : (2:ℝ)^(10*m) * (2^n * 2^m) ≤ (L:ℝ)^(5*n - (5*m+4)) := by
    rw [← pow_add,← pow_add]
    calc
      _ ≤ (2:ℝ)^(12 * (9 * (5*n - (5*m+4)))) := pow_le_pow_right₀ one_le_two (by omega)
      _ = ((4096:ℝ)^9)^(5*n - (5*m+4)) := by rw [pow_mul,pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hl _
  rw [mul_right_comm _ ((L:ℝ)^(5*m)),mul_assoc _ ((L:ℝ)^(5*m)),← pow_add (L:ℝ)]
  exact (mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ (L:ℝ)^(5*m+4) by positivity)).trans_eq (by
    rw [← pow_add,Nat.sub_add_cancel (by omega)])

lemma cover_power (hp : p ≤ 10) (_hz : X.image (up (L := L)) = Z) :
    polymerWeight L p Z * ((2:ℝ≥0∞)^X.card * 2^Z.card) ≤
      ENNReal.ofReal ((2:ℝ)^(10*Z.card)*(L:ℝ)^(5*Z.card)*(2^X.card*2^Z.card)) := by
  have hi : (2:ℝ)^(p * (Z.card:ℝ)) ≤ (2:ℝ)^(10*Z.card) := by
    rw [← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  unfold polymerWeight
  rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ (2:ℝ)^(10*Z.card)*(L:ℝ)^(5*Z.card) by positivity), ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^X.card),
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hi (by positivity))) zero_le

theorem cover_large (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    (hp : p ≤ 10) (hx : IsPoly L 0 X) (hz : X.image (up (L := L)) = Z) (hn : 9 ≤ X.card) :
    polymerWeight L p Z * ((2:ℝ≥0∞)^X.card * 2^Z.card) * ENNReal.ofReal ((L:ℝ)^4) ≤
      polymerWeight L 0 X := by
  have hL : 180 ≤ L := by exact_mod_cast (by linarith : (180:ℝ) ≤ L)
  have hg := clos_up ho hL hx.2 hx.1 hn
  rw [hz] at hg
  refine (mul_le_mul_of_nonneg_right (cover_power hp hz) zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),polymerWeight,zero_mul,Real.rpow_zero,one_mul]
  exact ENNReal.ofReal_le_ofReal (cover_num hl hg hn)

theorem cover_weight (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    (hp : p ≤ 10) (hx : IsPoly L 0 X) (hz : X.image (up (L := L)) = Z) :
    polymerWeight L p Z * ((2:ℝ≥0∞)^X.card * 2^Z.card) ≤
      ENNReal.ofReal ((4096:ℝ)^8) * polymerWeight L 0 X := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  by_cases hn : 9 ≤ X.card
  · exact (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr (one_le_pow₀ hL))).trans
      ((cover_large ho hl hp hx hz hn).trans
        (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (by norm_num))))
  have hm : Z.card ≤ X.card := hz ▸ card_image_le
  refine (cover_power hp hz).trans ?_
  rw [polymerWeight,zero_mul,Real.rpow_zero,one_mul,← ENNReal.ofReal_mul (by positivity),
    mul_right_comm,← pow_add,← pow_add,show (4096:ℝ)^8 = 2^96 by norm_num]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_right₀ one_le_two (by omega))
    (pow_le_pow_right₀ hL (by omega)) (by positivity) (by positivity))

end
end ConformalPhi4.BMS
