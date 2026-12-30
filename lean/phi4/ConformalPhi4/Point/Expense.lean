import ConformalPhi4.Point.MovingCharge

/-! 每层合并的费用。取离新锚最远的被并入根，用这一个距离
同时抵偿所有输入根的标度损失。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600

variable {ι : Type} {x y : Blk} {s : Finset ι} {i : ι} {r : ℕ} {d t : ℝ}

def separation (x y : Blk) : ℝ :=
  max 0 ((univ.sup' univ_nonempty fun j : Fin 3 => |(x.pos j : ℝ) - y.pos j|) - 1)

lemma sep_nn (x y : Blk) : 0 ≤ separation x y := le_max_left ..

lemma sep_symm (x y : Blk) : separation x y = separation y x := by
  unfold separation
  simp_rw [abs_sub_comm (x.pos _ : ℝ)]

lemma sep_le (j : Fin 3) (x y : Blk) :
    |(x.pos j : ℝ) - y.pos j| ≤ separation x y + 1 :=
  (le_sup' (fun k => |(x.pos k : ℝ) - y.pos k|) (mem_univ j)).trans
    ((sub_le_iff_le_add).mp (le_max_right ..))

lemma sep_gap (x y : Blk) :
    separation x y = 0 ∨ BlockGap {x} {y} (separation x y) := by
  by_cases h : separation x y = 0
  · exact .inl h
  right
  intro u hu v hv
  rw [mem_singleton.mp hu,mem_singleton.mp hv]
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun j : Fin 3 => |(x.pos j : ℝ) - y.pos j|)
  have ha := (sep_nn x y).lt_of_ne (Ne.symm h)
  unfold separation at ha ⊢
  refine ⟨j,?_⟩
  rw [hj] at ha ⊢
  rw [max_eq_right (by linarith [lt_max_iff.mp ha |>.resolve_left (lt_irrefl _)] : 0 ≤ |(x.pos j : ℝ) - y.pos j| - 1)]
  linarith

lemma sep_cover (L : ℕ) (x y : Blk) :
    let d := separation (parentMark L x) (parentMark L y)
    d = 0 ∨ BlockGap (cover L {x}) (cover L {y}) d := by
  intro d
  rcases sep_gap (parentMark L x) (parentMark L y) with h|h
  · exact .inl h
  right
  rw [cover,cover,image_singleton,image_singleton]
  intro u hu v hv
  rw [mem_singleton.mp hu,mem_singleton.mp hv]
  exact h (parentMark L x) (mem_singleton_self _) (parentMark L y) (mem_singleton_self _)

def loss (r : ℕ) := ((r:ℝ)+1)⁻¹
def stretch (r : ℕ) (d : ℝ) := (2:ℝ)^(loss r*d / (2*((r:ℝ)+1)))
def rebate (t d : ℝ) := (2:ℝ)^(-t*d/2)

lemma loss_pos (r : ℕ) : 0 < loss r := by unfold loss; positivity
lemma loss_le (r : ℕ) : loss r ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)
lemma stretch_pos (r : ℕ) (d : ℝ) : 0 < stretch r d := by unfold stretch; positivity
lemma stretch_mono (r : ℕ) : Monotone (stretch r) :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le one_le_two
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (loss_pos r).le) (by positivity))
lemma stretch_one (r : ℕ) (hd : 0 ≤ d) : 1 ≤ stretch r d := by
  simpa [stretch] using stretch_mono r hd

lemma rebate_pos (t d : ℝ) : 0 < rebate t d := by unfold rebate; positivity

lemma cancel_stretch (ht : loss r ≤ t) (hd : 0 ≤ d) {n : ℕ} (hn : n ≤ r) :
    rebate t d * stretch r d ^ n ≤ 1 := by
  rw [rebate,stretch,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_one_of_one_le_of_nonpos one_le_two
  have hu : (n:ℝ) ≤ r+1 := (Nat.cast_le.mpr hn).trans (by simp)
  have hp := loss_pos r
  have hv := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ loss r*d / (2*((r:ℝ)+1)) by positivity)
  have he : loss r*d / (2*((r:ℝ)+1)) * ((r:ℝ)+1) = loss r*d / 2 := by field_simp
  rw [he] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right ht hd]

lemma rebate_prod {a b : ι → ℝ} (ht : loss r ≤ t) (hd : 0 ≤ d) (hn : s.card ≤ r)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j)
    (h : ∀ j ∈ s, a j ≤ b j * stretch r d) :
    rebate t d * ∏ j ∈ s, a j ≤ ∏ j ∈ s, b j := by
  refine (mul_le_mul_of_nonneg_left (prod_le_prod ha h) (rebate_pos ..).le).trans ?_
  rw [prod_mul_distrib,prod_const,mul_left_comm]
  exact mul_le_of_le_one_right (prod_nonneg hb) (cancel_stretch ht hd hn)

lemma farthest {z : ι → Blk} (hi : i ∈ s) (hs : 1 < s.card) :
    ∃ j ∈ s, ∀ k ∈ s, ∃ l ∈ s, k ≠ l ∧ separation (z k) (z l) ≤ separation (z i) (z j) := by
  obtain ⟨j,hj,h⟩ := exists_max_image s (fun j => separation (z i) (z j)) ⟨i,hi⟩
  refine ⟨j,hj,fun k hk => ?_⟩
  by_cases he : k = i
  · subst k
    obtain ⟨l,hl,hn⟩ := exists_mem_ne hs i
    exact ⟨l,hl,Ne.symm hn,h l hl⟩
  exact ⟨i,hi,he,(sep_symm ..).trans_le (h k hk)⟩

end
end ConformalPhi4.Point
