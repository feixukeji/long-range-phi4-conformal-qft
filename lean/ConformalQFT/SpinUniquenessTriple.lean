import ConformalQFT.SpinUniquenessBridges

/-! Counting triples and bounding the bridge density by spin moments.
All edge sums are over the occurrences of the selected bonds. Repeated
indices are included, at a cost quadratic in the number selected. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {V Y : Type} {e : Y → Bond V} [Fintype Y] [DecidableEq Y]

def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

lemma ind_of {p : Prop} (h : p) : ind p = 1 := if_pos h
lemma ind_not {p : Prop} (h : ¬p) : ind p = 0 := if_neg h

def score (P : Wiring (Ends e)) (b d : Y → Bit) :=
  value P (coloring e) (twist e b) (parity d)

def bridges (P : Wiring (Ends e)) (S : Finset Y) := ∑ i ∈ S, score P (mark i) 0
def energy2 (P : Wiring (Ends e)) (S : Finset Y) :=
  ∑ i ∈ S, ∑ j ∈ S, score P (mark i + mark j) 0
def overlap2 (P : Wiring (Ends e)) (S : Finset Y) :=
  ∑ i ∈ S, ∑ j ∈ S, score P 0 (mark i + mark j)
def mixed3 (P : Wiring (Ends e)) (S : Finset Y) :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, score P (mark i) (mark j + mark k)
def sepCount (P : Wiring (Ends e)) (S : Finset Y) :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ind (between P i j k)

lemma parity_zero : parity (0 : Y → Bit) = 0 := by ext; simp [parity]
omit [Fintype Y] [DecidableEq Y] in
lemma twist_zero (e : Y → Bond V) : twist e 0 = 0 := by ext; simp [twist]

lemma score_bridge (P : Wiring (Ends e)) (i : Y) :
    score P (mark i) 0 = ind (bridge P i) := by
  rw [score,parity_zero,value_trivial]
  rfl

lemma score_link (P : Wiring (Ends e)) (i j : Y) :
    score P 0 (mark i + mark j) = ind (links P i j) := by
  rw [score,twist_zero,value_origin]
  rfl

lemma bridges_nn (P : Wiring (Ends e)) (S : Finset Y) : 0 ≤ bridges P S := by
  simp only [bridges,score_bridge]
  exact Finset.sum_nonneg fun _ _ => ind_nn _

lemma overlap_bounds (P : Wiring (Ends e)) (S : Finset Y) :
    0 ≤ overlap2 P S ∧ overlap2 P S ≤ (S.card:ℝ)^2 := by
  simp only [overlap2,score_link]
  refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ind_nn _,?_⟩
  simpa [sq] using (Finset.sum_le_sum (s := S) fun i _ =>
    Finset.sum_le_sum (s := S) fun j _ => ind_le (links P i j))

lemma energy_bounds (P : Wiring (Ends e)) (S : Finset Y) : bridges P S ^ 2 ≤ energy2 P S := by
  unfold bridges energy2
  rw [sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [score,parity_zero]
  rw [show twist e (mark i + mark j) = twist e (mark i) + twist e (mark j) by
      ext; simp [twist,mul_add]]
  exact value_add _ _ _ _

lemma sep_identity (P : Wiring (Ends e)) (S : Finset Y) :
    bridges P S * overlap2 P S - mixed3 P S = 2 * sepCount P S := by
  unfold bridges overlap2 mixed3 sepCount
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [score,parity_zero,twist_zero]
  exact deficit _ _ _ _

omit [Fintype Y] in
private lemma repeat_count (S : Finset Y) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (ind (i=j) + ind (i=k) + ind (j=k))) =
      3 * (S.card:ℝ)^2 := by
  simp only [Finset.sum_add_distrib,ind,Finset.sum_const,nsmul_eq_mul]
  simp [Finset.mul_sum]
  ring

variable [Fintype V] [DecidableEq V] {P : Wiring (Ends e)} {B : Set V}

private lemma triple (h : valid P) {i j k : Y}
    (hi : inside e B i) (hj : inside e B j) (hk : inside e B k) :
    ind (bridge P i) * (ind (bridge P j) * ind (bridge P k)) ≤
      ind (i=j) + ind (i=k) + ind (j=k) + ind (fork P B) +
      ind (between P i j k) + ind (between P j i k) + ind (between P k i j) := by
  have hnn := ind_nn (i=j)
  have hnn' := ind_nn (i=k)
  have hnn'' := ind_nn (j=k)
  have ha := ind_nn (fork P B)
  have hb := ind_nn (between P i j k)
  have hc := ind_nn (between P j i k)
  have hd := ind_nn (between P k i j)
  by_cases h1 : bridge P i
  case neg => rw [ind_not h1,zero_mul]; linarith
  rw [ind_of h1,one_mul]
  by_cases h2 : bridge P j
  case neg => rw [ind_not h2,zero_mul]; linarith
  rw [ind_of h2,one_mul]
  by_cases h3 : bridge P k
  case neg => rw [ind_not h3]; linarith
  rw [ind_of h3]
  by_cases hij : i = j
  · linarith [ind_of hij]
  by_cases hik : i = k
  · linarith [ind_of hik]
  by_cases hjk : j = k
  · linarith [ind_of hjk]
  rcases three_bridges h hi hj hk hij hik hjk h1 h2 h3 with he|he|he|he <;>
    linarith [ind_of he]

theorem cube_bound (h : valid P) (S : Finset Y) (hs : ∀ i ∈ S, inside e B i) :
    bridges P S ^ 3 ≤ 3 * (S.card:ℝ)^2 + (S.card:ℝ)^3 * ind (fork P B) + 3 * sepCount P S := by
  have ht := Finset.sum_le_sum (s := S) fun i hi => Finset.sum_le_sum (s := S) fun j hj =>
    Finset.sum_le_sum (s := S) fun k hk => triple h (hs i hi) (hs j hj) (hs k hk)
  have he1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ind (between P j i k)) = sepCount P S :=
    Finset.sum_comm
  have he2 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ind (between P k i j)) = sepCount P S := by
    simp_rw [Finset.sum_comm (s := S) (t := S) (f := fun j k => ind (between P k _ j))]
    exact Finset.sum_comm
  have he3 := repeat_count S
  simp only [Finset.sum_add_distrib] at ht he3
  rw [he1,he2,he3] at ht
  simp only [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at ht
  have he4 : ∑ i ∈ S, ind (bridge P i) = bridges P S := by simp [bridges,score_bridge]
  simp only [he4,← Finset.sum_mul] at ht
  unfold sepCount at *
  linarith

theorem bridge_inequality (h : valid P) (S : Finset Y) (hs : ∀ i ∈ S, inside e B i)
    {d r R : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hR : 0 < R) :
    3 * d^2 * bridges P S - 2*d^3 ≤
      3 * (S.card:ℝ)^2 + (S.card:ℝ)^4 / R + R^3 * ind (fork P B) +
      3/2 * (d * overlap2 P S - mixed3 P S +
        (energy2 P S - 2*d * bridges P S + d^2) / r + r * (S.card:ℝ)^4) := by
  let t := (S.card:ℝ)
  have hx : t^3 * ind (fork P B) ≤ t^4 / R + R^3 * ind (fork P B) := by
    rcases le_total t R with h|h
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h _) (ind_nn _)).trans
        (le_add_of_nonneg_left (by positivity))
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (ind_nn _))
      refine (mul_le_of_le_one_right (by unfold t; positivity) (ind_le _)).trans ?_
      rw [le_div_iff₀ hR,pow_succ t 3]
      exact mul_le_mul_of_nonneg_left h (by unfold t; positivity)
  have hy : (bridges P S - d) * overlap2 P S ≤
      (energy2 P S - 2*d * bridges P S + d^2) / r + r * t^4 := by
    have hl : overlap2 P S ^ 2 ≤ t^4 := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (overlap_bounds _ _).1 (overlap_bounds _ _).2 _
    rw [← sub_le_iff_le_add,le_div_iff₀ hr]
    nlinarith only [energy_bounds P S, mul_le_mul_of_nonneg_left hl (sq_nonneg r),
      sq_nonneg (bridges P S - d - r * overlap2 P S),sq_nonneg (bridges P S - d),
      sq_nonneg (r * overlap2 P S)]
  have hz := mul_nonneg (sq_nonneg (bridges P S - d)) (add_nonneg (bridges_nn P S)
    (show 0 ≤ 2*d by positivity))
  unfold t at hx hy
  linarith only [hz,hx,hy,cube_bound h S hs,sep_identity P S]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
