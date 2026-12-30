import ConformalQFT.WightmanPeak

/-! Quantitative nested domains for the ordered tube. Real spatial
coordinates do not enter the estimate. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {n : ℕ} {r s R : ℝ} {z w : Points n}

def window (n : ℕ) (R : ℝ) :=
  {z ∈ buffer n (8/R) | ∀ i, ‖z i 0‖ < R}

lemma window_open (n : ℕ) (R : ℝ) : IsOpen (window n R) := by
  refine (buffer_open n (8/R)).inter ?_
  change IsOpen {z : Points n | ∀ i, ‖z i 0‖ < R}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (show Continuous (fun z : Points n => ‖z i 0‖) by fun_prop) continuous_const

lemma window_eventually (hz : z ∈ buffer n 0) : ∀ᶠ R in atTop, z ∈ window n R := by
  have ht : Tendsto (fun R : ℝ => 8/R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 8
  exact (ht.eventually (buffer_eventually hz)).and (eventually_all.mpr fun i =>
    eventually_gt_atTop _)

lemma window_line (hz : z ∈ window n R) {t : ℂ} (ht : t ∈ spine) : lineTo z t ∈ window n R :=
  ⟨line_buffer hz.1 ht, fun i => (tilt_time ht _).trans_lt (hz.2 i)⟩

lemma step_forward {u : TubePoint} (hu : ‖u‖ ≤ r) (hr : 3*r ≤ s) :
    u+timeStep s ∈ closedUpper := by
  have h (i) : |(u i).im| ≤ r := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm u i).trans hu)
  have hn := (norm_nonneg _).trans hu
  have h₀ : 2*r ≤ (u 0).im+s := by linarith [(abs_le.mp (h 0)).1]
  change 0 ≤ ((u+timeStep s) 0).im ∧
    ((u+timeStep s) 1).im^2+((u+timeStep s) 2).im^2-((u+timeStep s) 0).im^2 ≤ 0
  simp [timeStep,wick]
  constructor
  · linarith
  have hh (i) : (u i).im^2 ≤ r^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  nlinarith [hh 1,hh 2,pow_le_pow_left₀ (by positivity) h₀ 2]

lemma buffer_ball (hz : z ∈ buffer n s) {d : ℝ} (hw : dist w z ≤ d) (hr : r+3*d ≤ s) :
    w ∈ buffer n r := by
  rw [dist_eq_norm] at hw
  have h (i) : ‖w i-z i‖ ≤ d := (norm_le_pi_norm (w-z) i).trans hw
  constructor
  · intro i
    have he := upper_add (hz.1 i) (step_forward (h i) (show 3*d ≤ s-r by linarith))
    rw [show timeStep (s-r) = timeStep s-timeStep r by rw [eq_sub_iff_add_eq,
      ← timeStep_add,sub_add_cancel]] at he
    convert he using 1
    abel
  intro i j hij
  have h' := (norm_sub_le (w j-z j) (w i-z i)).trans (add_le_add (h j) (h i))
  have he := upper_add (hz.2 i j hij) (step_forward h' (show 3*(d+d) ≤ 2*s-2*r by linarith))
  rw [show timeStep (2*s-2*r) = timeStep (2*s)-timeStep (2*r) by rw [eq_sub_iff_add_eq,
    ← timeStep_add,sub_add_cancel]] at he
  convert he using 1
  abel

lemma step_gap (u : TubePoint) (s : ℝ) :
    u-timeStep s ∈ upper ↔ spatial u + s < (u 0).im := by
  rw [upper_iff]
  simp [timeStep,wick,spatial,lt_sub_iff_add_lt]

lemma one_gap {u : TubePoint} (hR : 1 ≤ R)
    (hs : 0 ≤ s) (hs' : s ≤ 2/R) (hu : u-timeStep (s+1/R) ∈ upper)
    (hn : ‖u 0‖ < 6*R) : inside (10*R) (u-timeStep s) := by
  have hp := zero_lt_one.trans_le hR
  have hd : 1/(10*R) ≤ 1/R := one_div_le_one_div_of_le hp (by linarith)
  constructor
  · rw [← step_gap,sub_sub,← timeStep_add,step_gap]
    rw [step_gap] at hu
    linarith
  rw [Pi.sub_apply]
  have ht : ‖timeStep s 0‖ = s := by simp [timeStep,wick,abs_of_nonneg hs]
  have h₂ : 2/R ≤ 2 := (div_le_self (by norm_num) hR)
  exact (norm_sub_le ..).trans_lt (by linarith)

lemma window_ball (hz : z ∈ window n R) (hw : dist w z ≤ 1/R) :
    w ∈ buffer n (5/R) := by
  exact buffer_ball hz.1 hw (by ring_nf; exact le_rfl)

lemma window_gaps (hR : 1 ≤ R) (hz : z ∈ window n R) (hw : dist w z ≤ 1/R)
    {a : Sites n} (ha : ∀ i, ‖a i‖ ≤ 1/R) (hr : 0 ≤ r) (hr' : r ≤ 1/R) :
    freeGaps r (rotate a+w) ∈ region n (10*R) := by
  have hp := zero_lt_one.trans_le hR
  have h₀ : 1/R ≤ 1 := div_le_self zero_le_one hR
  have h₂ : 2/R = 2*(1/R) := by ring
  have h₅ : 5/R = 5*(1/R) := by ring
  have h : rotate a+w ∈ buffer n (r+1/R) := rotated_buffer
    (buffer_mono (by linarith : 1/R+(r+1/R) ≤ 5/R) (window_ball hz hw)) ha
  have ht (i) : ‖(rotate a+w) i 0‖ < 3*R := by
    have h₁ : ‖(rotate a) i 0‖ ≤ 1/R := (norm_le_pi_norm _ _).trans
      ((norm_le_pi_norm _ _).trans (rotate_small (by positivity) ha))
    have h₂ : ‖w i 0-z i 0‖ ≤ 1/R := (norm_le_pi_norm (w i-z i) 0).trans
      ((norm_le_pi_norm (w-z) i).trans (dist_eq_norm w z ▸ hw))
    rw [Pi.add_apply,Pi.add_apply]
    exact (norm_add_le ..).trans_lt (by linarith [norm_sub_norm_le (w i 0) (z i 0),hz.2 i])
  intro i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases i using Fin.cases with
    | zero => exact one_gap hR hr (by linarith) (h.1 0) (by linarith [ht 0])
    | succ i =>
      rw [freeGaps,Fin.cons_succ]
      have he := h.2 i.castSucc i.succ Fin.castSucc_lt_succ
      rw [step_gap] at he
      refine one_gap hR (by positivity) (by linarith) (step_gap .. |>.mpr (by linarith)) ?_
      rw [Pi.sub_apply]
      exact (norm_sub_le ..).trans_lt (by linarith [ht i.succ,ht i.castSucc])

end
end ConformalQFT.Spacetime.Wick
