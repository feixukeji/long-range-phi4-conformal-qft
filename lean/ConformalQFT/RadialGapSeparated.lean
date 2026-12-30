import ConformalQFT.RadialGapLeaf

/-! Summing the first contact. The factors exponential in the remaining
depth are dominated by an exponential in the spatial separation. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Point (Leaf Paths fund scalePrice Follows)
open Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ} {δ K : ℝ}

def distanceGain (P : Plan N) (δ : ℝ) (l : ℕ) := (2:ℝ)^(1 - δ/4 * (P.L:ℝ)^l)

lemma distance_pos (P : Plan N) (δ : ℝ) (l : ℕ) : 0 < distanceGain P δ l :=
  Real.rpow_pos_of_pos zero_lt_two _

lemma distance_le {x y : Flow.E3} {u v : Blk} (hx : x ∈ cube u.pos) (hy : y ∈ cube v.pos)
    (h : δ * (P.L:ℝ)^l ≤ ‖euclid x - euclid y‖) :
    sepFactor u v ≤ distanceGain P δ l := by
  have hb := Point.cube_estimate hx hy (fun j => Point.sep_le j _ _) (by linarith [Point.sep_nn u v])
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

lemma distance_sum (P : Plan N) (hδ : 0 < δ) {J : ℝ} (hJ : 0 < J) :
    Summable (fun l => J^l * distanceGain P δ l) := by
  have hL := P.L1
  have he : 0 < δ/4 * ((P.L:ℝ)-1) := by have := sub_pos.mpr hL; positivity
  have ht : Tendsto (fun l : ℕ => -(δ/4 * ((P.L:ℝ)-1) * (P.L:ℝ)^l)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop_atTop_of_one_lt hL).const_mul_atTop he)
  have hz := ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp ht).const_mul J
  rw [mul_zero] at hz
  refine summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num) ?_
  filter_upwards [hz.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with l hl
  rw [Real.norm_of_nonneg (mul_pos (pow_pos hJ _) (distance_pos ..)).le,
    Real.norm_of_nonneg (mul_pos (pow_pos hJ _) (distance_pos ..)).le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl
    (mul_pos (pow_pos hJ _) (distance_pos P δ l)).le)
  dsimp only [distanceGain,Function.comp_apply]
  rw [pow_succ,pow_succ,show 1 - δ/4 * ((P.L:ℝ)^l * P.L) =
    -(δ/4 * ((P.L:ℝ)-1) * (P.L:ℝ)^l) + (1 - δ/4 * (P.L:ℝ)^l) by ring,Real.rpow_add zero_lt_two]
  ring

local notation "Δ" => scalingDimension ε
local notation "β" => (P.L:ℝ)^(-scalingDimension ε)
local notation "M" => scalePrice P C ε K

def billAt (U : PairPlan P) (C e δ : ℝ) (r l : ℕ) :=
  layerCost U C e r * ((crude U C r / ((P.L:ℝ)^(-scalingDimension e))^r)^l * distanceGain P δ l)

lemma bill_nn (A : D.Dynamics P ε) (U : PairPlan P) (C δ : ℝ) (r l : ℕ) :
    0 ≤ billAt U C ε δ r l := by
  have := layer_nn A U C r
  have := crude_pos U C r
  have := distance_pos P δ l
  unfold billAt
  positivity

lemma bills_summable (U : PairPlan P) (C e : ℝ) (hδ : 0 < δ) (r : ℕ) :
    Summable (billAt U C e δ r) := by
  have := crude_pos U C r
  have hβ : 0 < (P.L:ℝ)^(-scalingDimension e) := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  exact (distance_sum P hδ (J := crude U C r / ((P.L:ℝ)^(-scalingDimension e))^r)
    (by positivity)).mul_left _

lemma bill_eq (U : PairPlan P) (C ε δ M' : ℝ) (r n l : ℕ) :
    billAt U C ε δ r l * fund P (scalingDimension ε) M' (n+1+l)^r =
      layerCost U C ε r * crude U C r ^ l * distanceGain P δ l *
        fund P (scalingDimension ε) M' (n+1)^r := by
  have hp : 0 < ((P.L:ℝ)^(-scalingDimension ε)) := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  rw [billAt,fund,fund,pow_add,← mul_assoc M',mul_pow,div_pow,← pow_mul,← pow_mul, Nat.mul_comm l r]
  field_simp

variable [NeZero P.L]

lemma carry_path (d : Limit.PointCase F U ν) (V : Paths F K) (k : ℕ) (hn : 0 < r)
    (y : Fin r → Blk) (x : Fin r → Flow.E3) (hy : ∀ i, (y i).lev = 0)
    (hx : ∀ i, x i ∈ cube (y i).pos)
    (hcenter : ∀ i, 2*‖euclid (x i)‖ < (P.L:ℝ)^(n+l))
    (hsep : ∀ i j, i ≠ j → δ * (P.L:ℝ)^(n+l) ≤ ‖euclid (x i) - euclid (x j)‖)
    (p : Fin r → Leaf A g m n (fund P Δ M n))
    (hf : ∀ i, Follows (V.run (y i) (x i) (hy i) (hx i)) (p i)) :
    Carried F n l k (many A g m n univ (clean p))
      ((1 + ∑ j ∈ range l, billAt U C ε δ r j) * fund P Δ M (n+l)^r) := by
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have hmid (u v : ℕ) (z : Blk) :
      Initial.anchorAt P.L (Initial.anchorAt P.L z u) v = Initial.anchorAt P.L z (u+v) := by
    induction v with
    | zero => rfl
    | succ v ih => rw [Initial.anchor_step,ih]; rfl
  induction l generalizing n with
  | zero =>
    have h := many_end d n k hne (p := fun i => (p i).clean) (a := fun _ => fund P Δ M n)
      (fun i _ => (hf i).1.trans (Limit.PointCase.close_anchor P (hy i) (hx i) (hcenter i)))
      (fun i _ => (p i).cleanReal) (fun _ _ => Point.fund_pos P _ V.price_pos n)
      (fun i _ => (p i).cleanCost.size zero_le_one)
    simpa using! h
  | succ l ih =>
    have he : n + (l+1) = n+1+l := by omega
    have hc (i) (_ : i ∈ univ) : AtCenter P (l+1) (p i).raw.site := by
      rw [AtCenter,← (p i).place,(hf i).1,hmid]
      exact Limit.PointCase.close_anchor P (hy i) (hx i) (hcenter i)
    choose q hq hv using fun i => Point.follow_move d
      ((V.run (y i) (x i) (hy i) (hx i)).exact_step n) (hf i) (V.enough _ _ (hy i) (hx i) n)
    rw [he] at hcenter hsep ⊢
    have hq' (i) : Follows (V.run (y i) (x i) (hy i) (hx i)) (q i) := hq i
    have hh := ih hcenter hsep q hq'
    have hd (i : Fin r) (_ : i ∈ univ) (j : Fin r) (_ : j ∈ univ) (hij : i ≠ j) :
        sepFactor (q i).raw.site (q j).raw.site ≤ distanceGain P δ l := by
      rw [← (q i).place,← (q j).place]
      refine distance_le (Point.Follows.site (hq' i)) (Point.Follows.site (hq' j)) ?_
      have hL := pow_pos (zero_lt_one.trans P.L1) (n+1)
      rw [location_eq,location_eq,map_smul,map_smul,← smul_sub,norm_smul_of_nonneg
        (inv_pos.mpr hL).le,le_inv_mul_iff₀ hL]
      rw [mul_left_comm,← pow_add]
      exact hsep i j hij
    have h := next_leaves d (by simp : (univ : Finset (Fin r)).card = r) hne hc
      (fun i _ => hv i) (Point.fund_pos P _ V.price_pos _) (distance_pos ..) hd hh
    rw [sum_range_succ,← add_assoc,add_mul,bill_eq]
    exact h

end
end ConformalQFT.Radial.Mark
