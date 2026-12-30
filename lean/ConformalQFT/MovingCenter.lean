import ConformalQFT.LatticeDefinitions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The moving reference coupling of §4.4. The fixed point attracts from
both sides, and the one-step contraction of the normalized deviation has
a gap proportional to the sum of the fixed and current couplings. -/

namespace ConformalQFT.Lattice.Moving

open Set Filter Topology

noncomputable def rate (a b x : ℝ) := 1+a*b-a*x

noncomputable def center (a b g : ℝ) : ℕ → ℝ
  | 0 => g
  | k+1 => center a b g k * rate a b (center a b g k)

noncomputable def factor (a b x : ℝ) := (1+a*b-2*a*x) / (rate a b x)^(3/2:ℝ)

variable {a b G g g' x : ℝ}

lemma rate_bounds (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) G) (hG : a*G ≤ 1/4)
    (hx : x ∈ Ioo (0:ℝ) G) : rate a b x ∈ Icc (3/4:ℝ) (5/4) := by
  unfold rate
  constructor
  · linarith [mul_pos ha hb.1, mul_lt_mul_of_pos_left hx.2 ha]
  · linarith [mul_pos ha hx.1, mul_lt_mul_of_pos_left hb.2 ha]

theorem factor_gap {a b G x : ℝ} (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) G)
    (hG : a*G ≤ 1/4) (hx : x ∈ Ioo (0:ℝ) G) :
    rate a b x ∈ Icc (3/4:ℝ) (5/4) ∧ 0 ≤ factor a b x ∧ a*(b+x)/4 ≤ 1-factor a b x := by
  have hr := rate_bounds ha hb hG hx
  have hr₀ : 0 < rate a b x := by linarith [hr.1]
  have hd : 0 < (rate a b x)^(3/2:ℝ) := Real.rpow_pos_of_pos hr₀ _
  have hu : (rate a b x)^(3/2:ℝ) ≤ 2 := by
    calc
      _ ≤ (5/4:ℝ)^(3/2:ℝ) := Real.rpow_le_rpow hr₀.le hr.2 (by norm_num)
      _ ≤ (5/4:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_two]; norm_num
  have hl := one_add_mul_self_le_rpow_one_add (show -1 ≤ rate a b x - 1 by linarith)
    (by norm_num : (1:ℝ) ≤ 3/2)
  rw [add_sub_cancel] at hl
  refine ⟨hr, div_nonneg ?_ hd.le, ?_⟩
  · linarith [mul_pos ha hb.1, mul_lt_mul_of_pos_left hx.2 ha]
  · rw [le_sub_comm, factor, div_le_iff₀ hd]
    have h := mul_le_mul_of_nonneg_left hu (mul_pos ha (add_pos hb.1 hx.1)).le
    unfold rate at *
    linarith only [hl, h]

lemma center_between (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) G) (hG : a*G ≤ 1/4)
    (hg : g ∈ Ioo (0:ℝ) G) (k : ℕ) :
    center a b g k ∈ Icc (min g b) (max g b) := by
  induction k with
  | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | succ k ih =>
    let y := center a b g k
    have hy : 0 < y := (lt_min hg.1 hb.1).trans_le ih.1
    have hy' : y < G := ih.2.trans_lt (max_lt hg.2 hb.2)
    have hl : 0 ≤ 1 - a*y := by linarith [mul_lt_mul_of_pos_left hy' ha]
    have hr := (mul_pos ha hy).le
    have he : center a b g (k+1) = (1-a*y) * y + a*y*b := by
      rw [center, rate]
      unfold y
      ring
    rw [he]
    refine (convex_Icc (min g b) (max g b)) ih ⟨min_le_right _ _, le_max_right _ _⟩
      hl hr (by ring)

lemma center_mem (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) G) (hG : a*G ≤ 1/4)
    (hg : g ∈ Ioo (0:ℝ) G) (k : ℕ) : center a b g k ∈ Ioo (0:ℝ) G := by
  have h := center_between ha hb hG hg k
  exact ⟨(lt_min hg.1 hb.1).trans_le h.1, h.2.trans_lt (max_lt hg.2 hb.2)⟩

lemma center_error (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) G) (hG : a*G ≤ 1/4)
    (hg : g ∈ Ioo (0:ℝ) G) (k : ℕ) :
    |center a b g k - b| ≤ |g-b| * (1-a*min g b)^k := by
  induction k with
  | zero => simp [center]
  | succ k ih =>
    have hy := center_mem ha hb hG hg k
    have hl : 0 ≤ 1 - a*center a b g k := by linarith [mul_lt_mul_of_pos_left hy.2 ha]
    have hu := mul_le_mul_of_nonneg_left (center_between ha hb hG hg k).1 ha.le
    rw [show center a b g (k+1) - b = (center a b g k - b) * (1 - a * center a b g k) by
      rw [center, rate]; ring, abs_mul, abs_of_nonneg hl, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (sub_le_sub_left hu _) hl ((abs_nonneg _).trans ih)

theorem center_limit {a b G g : ℝ} (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) G) (hG : a*G ≤ 1/4)
    (hg : g ∈ Ioo (0:ℝ) G) :
    (∀ k, center a b g k ∈ Icc (min g b) (max g b)) ∧ Tendsto (center a b g) atTop (𝓝 b) ∧
      ∀ k j : ℕ, center a b g (k+j) ≤ center a b g k * (1+a*b)^j := by
  refine ⟨center_between ha hb hG hg, ?_, fun k j => ?_⟩
  · have h₀ : 0 ≤ 1-a*min g b := by
      linarith [mul_lt_mul_of_pos_left ((min_le_left g b).trans_lt hg.2) ha]
    have h₁ : 1-a*min g b < 1 := sub_lt_self _ (mul_pos ha (lt_min hg.1 hb.1))
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero (fun _ => abs_nonneg _) (center_error ha hb hG hg) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul |g-b|
  · induction j with
    | zero => simp
    | succ j ih =>
      have hy := (center_mem ha hb hG hg (k+j)).1
      rw [← Nat.add_assoc, center, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_pos ha hy).le) hy.le).trans
        (mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one (mul_pos ha hb.1).le))

theorem ratio_control {a b G g g' : ℝ} (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) G)
    (hG : a*G ≤ 1/4) (hg : g ∈ Ioo (0:ℝ) G) (hg' : g' ∈ Ioo (0:ℝ) G)
    (hgg : g ≤ g') (k : ℕ) :
    center a b g k ≤ center a b g' k ∧ center a b g' k / center a b g k ≤ g'/g := by
  induction k with
  | zero => exact ⟨hgg, le_rfl⟩
  | succ k ih =>
    let x := center a b g k
    let y := center a b g' k
    have hx : x ∈ Ioo (0:ℝ) G := center_mem ha hb hG hg k
    have hy : y ∈ Ioo (0:ℝ) G := center_mem ha hb hG hg' k
    have hxy : x ≤ y := ih.1
    have hr : 0 < rate a b x := by linarith [(rate_bounds ha hb hG hx).1]
    have hd : 0 ≤ 1+a*b-a*x-a*y := by
      linarith [mul_pos ha hb.1, mul_lt_mul_of_pos_left hx.2 ha, mul_lt_mul_of_pos_left hy.2 ha]
    change x * rate a b x ≤ y * rate a b y ∧ y * rate a b y / (x * rate a b x) ≤ g'/g
    constructor
    · unfold rate
      linarith only [mul_nonneg (sub_nonneg.mpr hxy) hd]
    · refine le_trans ?_ ih.2
      change y * rate a b y / (x * rate a b x) ≤ y / x
      rw [div_le_div_iff₀ (mul_pos hx.1 hr) hx.1, mul_assoc, mul_comm (rate a b y)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy ha.le) _) hx.1.le) hy.1.le

end ConformalQFT.Lattice.Moving
