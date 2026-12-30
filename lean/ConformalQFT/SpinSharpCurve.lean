import ConformalQFT.SpinSharpPath

/-! The comparison curve, including the extra vertex for the field.
On a contact with the line `a*r` all the ordinary-site magnetizations
are bounded by `a*r`. The squared factor in ABF then pays for the
change of the pair interactions, which is of order `a^2`. -/
namespace ConformalQFT.Lattice.SpinSharp
open Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type}

def net (K : Bonds V) (h : ℝ) : Bonds (Option V)
  | (some i,some j) => K (i,j)
  | (some _,none) => h
  | _ => 0

def curve (K : Bonds V) (a k r : ℝ) :=
  net (fun e => (1+4*a^2*r^2) * K e) (k*(r+r^3))

def speed (K : Bonds V) (a k r : ℝ) :=
  net (fun e => 8*a^2*r * K e) (k*(1+3*r^2))

lemma curve_deriv (K : Bonds V) (a k r : ℝ) (e : Option V × Option V) :
    HasDerivAt (fun t => curve K a k t e) (speed K a k r e) r := by
  rcases e with ⟨_|i,_|j⟩
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · have h := ((hasDerivAt_id' r).add ((hasDerivAt_id' r).pow 3)).const_mul k
    simpa [curve,speed,net] using h
  · have h := ((((hasDerivAt_id' r).pow 2).const_mul (4*a^2)).const_add 1).mul_const (K (i,j))
    simp only [curve,speed,net]
    convert h using 1 <;> try rfl
    norm_num
    left
    ring

variable [DecidableEq V] [Fintype V] {K : Bonds V} {a k R : ℝ}

def mag (K : Bonds V) (h : ℝ) (x : V) := corr (net K h) univ (some x) none

lemma mag_zero (K : Bonds V) (x : V) : mag K 0 x = 0 := by
  let S := ({none} : Finset (Option V))
  have hw (p : Config (Option V)) : wt (net K 0) univ (turn S p) = wt (net K 0) univ p := by
    refine prod_congr rfl fun ⟨i,j⟩ _ => ?_
    cases i <;> cases j <;> simp [net, edge, spin, turn, S]
  have ht : total (net K 0) univ (fun p => spin p (some x) * spin p none) =
      -total (net K 0) univ (fun p => spin p (some x) * spin p none) := by
    unfold total
    rw [← sum_neg_distrib]
    refine Fintype.sum_bijective (turn S) (Function.Involutive.bijective (turn_twice S)) _ _
      fun p => ?_
    simp only [hw, turn_in _ (show none ∈ S by simp [S]),
      turn_out _ (show some x ∉ S by simp [S]), mul_neg, neg_neg]
  unfold mag corr
  rw [show total (net K 0) univ (fun p => spin p (some x) * spin p none) = 0 by linarith, zero_div]

def rate (K : Bonds V) (a k : ℝ) (x : V) (r : ℝ) :=
  ∑ e, speed K a k r e * response (curve K a k r) univ (some x) none e.1 e.2

lemma rate_zero (K : Bonds V) (a k : ℝ) (x : V) :
    rate K a k x 0 = k * ∑ y, corr (net K 0) univ (some x) (some y) := by
  have h (i : V) : corr (net K 0) univ (some i) none = 0 := mag_zero K i
  simp [rate, Fintype.sum_prod_type, Fintype.sum_option, speed, curve, net,
    resp_same, h, mul_sum]

private lemma compare_pair {r : ℝ} (ha : a ≤ 1/2) (ha' : 0 < a)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    (1+r^2) * ((1+4*a^2*r^2) * (2*(a*r)^2)) ≤ r * (8*a^2*r) := by
  have hr' : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
  have h : 4*a^2*r^2 ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hr').trans (by nlinarith)
  calc
    _ ≤ 2 * (2 * (2*(a*r)^2)) := by gcongr <;> linarith
    _ = _ := by ring

private lemma rate_bound (hK : ∀ e, 0 ≤ K e) (ha : 0 < a) (ha' : a ≤ 1/2) (hk : 0 ≤ k)
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (x : V)
    (hm : ∀ i, corr (curve K a k r) univ (some i) none ≤ a*r)
    (he : corr (curve K a k r) univ (some x) none = a*r) : a < rate K a k x r := by
  let J := curve K a k r
  have h0 := hr.1
  have hJ : ∀ e, 0 ≤ J e := by
    rintro ⟨_|i,_|j⟩ <;> simp only [J,curve,net] <;> first | exact le_rfl | positivity |
      exact mul_nonneg (by positivity) (hK _)
  have h (e : Option V × Option V) :
      (1+r^2) * (J e * (flux J univ (some x) none e.1 e.2 + flux J univ (some x) none e.2 e.1)) ≤
      r * (speed K a k r e * response J univ (some x) none e.1 e.2) := by
    rcases e with ⟨_|i,_|j⟩
    · simp [J,curve,net,speed]
    · simp [J,curve,net,speed]
    · dsimp only
      rw [flux_ghost _ _ _ _ _ (by simp), ← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (resp_nn hJ _ _ _ _ _)
      simp only [J,curve,net,speed]
      have h1 := mul_nonneg (show 0 ≤ k*r^3 by positivity)
        (show 0 ≤ 1-r^2 by nlinarith [hr.2])
      linarith only [h1]
    · dsimp only
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (flux_le hJ _ _ _ _ _ (hm i) (hm j)) (hJ _))
          (by positivity)) ?_
      rw [← mul_assoc (J _), ← mul_assoc, ← mul_assoc r]
      apply mul_le_mul_of_nonneg_right _ (resp_nn hJ _ _ _ _ _)
      simp only [J,curve,net,speed]
      linarith only [mul_le_mul_of_nonneg_right (compare_pair ha' ha hr) (hK (i,j))]
  have hs := sum_le_sum (s := univ) fun e _ => h e
  rw [← mul_sum, ← mul_sum] at hs
  have hb := mul_le_mul_of_nonneg_left (abf hJ univ (some x) none)
    (show 0 ≤ 1+r^2 by positivity)
  rw [add_comm (_^3), mul_add] at hb
  change corr J univ (some x) none = a*r at he
  rw [he] at hb
  have ht : (1+r^2)*a^2 < 1 := by
    have hs' : 1+r^2 < 2 := by nlinarith [hr.2]
    nlinarith [mul_lt_mul_of_pos_right hs' (pow_pos ha 2)]
  apply lt_of_mul_lt_mul_left _ hr.1.le
  unfold rate
  change r*a < r * ∑ e, speed K a k r e * response J univ (some x) none e.1 e.2
  linarith only [hb,hs,mul_lt_mul_of_pos_right ht (show 0 < a*r^3 by positivity)]

lemma curve_bound (hK : ∀ e, 0 ≤ K e) (ha : 0 < a) (ha' : a ≤ 1/2) (hk : 0 ≤ k)
    (hR : R ∈ Set.Ioc (0:ℝ) 1)
    (hend : ∀ i, corr (curve K a k R) univ (some i) none < a*R) (x : V) :
    k * (∑ y, corr (net K 0) univ (some x) (some y)) ≤ a := by
  let f (i : V) (r : ℝ) := corr (curve K a k r) univ (some i) none / a
  rw [← rate_zero K a, ← div_le_one ha]
  refine slope_bound (f := f) (d := fun i r => rate K a k i r / a) hR.1
    (fun i r => (corr_deriv (curve_deriv K a k r) univ (some i) none).div_const a)
    ?_ (fun i => (div_lt_iff₀ ha).mpr (by rw [mul_comm]; exact hend i)) ?_ x
  · intro i
    have h : curve K a k 0 = net K 0 := by simp [curve]
    unfold f
    rw [h, show corr (net K 0) univ (some i) none = 0 from mag_zero K i,zero_div]
  · intro r hr hm i he
    apply (one_lt_div ha).mpr
    exact rate_bound hK ha ha' hk ⟨hr.1,hr.2.trans_le hR.2⟩ i
      (fun j => by rw [mul_comm]; exact (div_le_iff₀ ha).mp (hm j))
      (by rw [mul_comm]; exact (div_eq_iff ha.ne').mp he)

end
end ConformalQFT.Lattice.SpinSharp
