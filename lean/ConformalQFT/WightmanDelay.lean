import ConformalQFT.WightmanSpacelike

/-! A second height schedule with a tie at the first two sites.
The sum with the ordinary schedule retains the full original margin. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Projective
noncomputable section
set_option maxHeartbeats 1250000
variable {n m : ℕ} {s t : ℝ} {x : Sites n} {z : Points n}

def lag (i : Fin n) : ℝ := ↑(max 1 i.val)
def delay (n : ℕ) (s : ℝ) : Points n := fun i => timeStep (s*lag i)
def stagger (s t : ℝ) (x : Sites n) := plane (height t) x + delay n s

lemma lag_pos (i : Fin n) : 0 < lag i := by
  unfold lag; positivity

lemma lag_mono {i j : Fin n} (h : i ≤ j) : lag i ≤ lag j := by
  unfold lag
  exact_mod_cast max_le_max le_rfl (show i.val ≤ j.val from h)

@[simp] lemma delay_zero (n : ℕ) : delay n 0 = 0 := by funext i; simp [delay]

@[fun_prop] lemma delay_cont (n : ℕ) : Continuous (delay n) :=
  continuous_pi fun _ => continuous_step.comp (continuous_id.mul continuous_const)

@[fun_prop] lemma stagger_cont (s : ℝ) : Continuous (Function.uncurry (stagger (n := n) s)) :=
  verticalPoint_cont.add continuous_const

lemma step_diff (a b : ℝ) : timeStep a - timeStep b = timeStep (a-b) := by
  rw [eq_comm,eq_sub_iff_add_eq,← timeStep_add,sub_add_cancel]

lemma step_closed {u : ℝ} (hu : 0 ≤ u) : timeStep u ∈ closedUpper :=
  wick_mem_closed (by simpa)

lemma delay_buffer {a : ℝ} (hs : 0 ≤ s) (hz : z ∈ buffer n a) : z+delay n s ∈ buffer n a := by
  constructor
  · intro i
    rw [Pi.add_apply,add_sub_right_comm]
    exact upper_add (hz.1 i) (step_closed (mul_nonneg hs (lag_pos i).le))
  intro i j hij
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_sub_right_comm,delay,delay,step_diff]
  exact upper_add (hz.2 i j hij) (step_closed
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (lag_mono hij.le) hs)))

lemma stagger_buffer (hs : 0 ≤ s) (ht : 0 < t) (x : Sites n) :
    stagger s t x ∈ buffer n (t/4) :=
  delay_buffer hs (plane_buffer _ (by simpa) (by rw [height_im]; linarith))

lemma stagger_mem (hs : 0 ≤ s) (ht : 0 < t) (x : Sites n) : stagger s t x ∈ buffer n 0 :=
  buffer_mono (by positivity) (stagger_buffer hs ht x)

lemma stagger_zero (s : ℝ) (x : Sites n) : stagger s 0 x = realSites x+delay n s := by
  rw [stagger,vertical_zero]

lemma stagger_point (hs : 0 < s) (x : Sites n) (i : Fin n) : stagger s 0 x i ∈ upper := by
  rw [stagger_zero,Pi.add_apply,add_comm]
  exact upper_add (wick_upper.mpr (by simpa using mul_pos hs (lag_pos i))) (realPt_closed _)

lemma stagger_gap (hs : 0 < s) (x : Sites (n+2)) {i j : Fin (n+2)} (h : i < j) :
    stagger s 0 x j-stagger s 0 x i ∈ upper ∨
      stagger s 0 x j-stagger s 0 x i = realPt (x 1-x 0) := by
  rw [stagger_zero,Pi.add_apply,Pi.add_apply,add_sub_add_comm,delay,delay,step_diff]
  have he : realSites x j - realSites x i = realPt (x j-x i) := by
    funext k; simp [realSites,realPt]
  rw [he]
  by_cases hij : i = 0 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := hij
    right
    simp [lag]
  left
  have hne : ¬(i.val = 0 ∧ j.val = 1) := fun h => hij ⟨Fin.ext h.1,Fin.ext h.2⟩
  have h' : lag i < lag j := by
    unfold lag
    exact_mod_cast (show max 1 i.val < max 1 j.val by omega)
  rw [add_comm]
  exact upper_add (wick_upper.mpr (by simpa using sub_pos.mpr (mul_lt_mul_of_pos_left h' hs)))
    (realPt_closed _)

lemma stagger_turn {a : Points m} (ha : a ∈ buffer m 0) (hs : 0 < s) {x : Sites (n+2)}
    (hx : 0 < interval (x 1-x 0)) : turnable (joined a (stagger s 0 x)) := by
  obtain ⟨ha₁,ha₂⟩ := in_buffer.mp ha
  apply turnable_of_gaps hx
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at hij <;>
    simp only [joined,Fin.append_left,Fin.append_right]
  · exact Or.inl (mirror_reverse (ha₂ _ _ (Fin.rev_lt_rev.mpr (by omega))))
  · exact Or.inl (mirror_cross (ha₁ _) (stagger_point hs _ _))
  · omega
  · exact stagger_gap hs x (by omega)

end
end ConformalQFT.Spacetime.Wick
