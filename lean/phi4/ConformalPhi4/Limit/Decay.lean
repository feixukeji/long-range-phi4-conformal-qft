import ConformalPhi4.Limit.Neutral
import ConformalPhi4.Abstract.Scalar

/-! (4.2) 的商空间估计。通过推进同一个无源代表并取幅度之比，
不需要在中途把等价活动度当成点态相等。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C K b c H R δ : ℝ} {A : D.Dynamics P ε} {n : ℕ}

lemma normH_sub (x y : Center A) : normH (x-y) ≤ normH x + normH y := by
  have h : normH (-y) = normH y := by unfold normH; rw [map_neg_eq_map]
  rw [sub_eq_add_neg]
  exact (normH_add x (-y)).trans_eq (by rw [h])

lemma normH_restore (x y : Center A) (a : ℝ) :
    normH x ≤ normH (x - a • y) + |a| * normH y := by
  rw [← normH_smul]
  exact (congrArg normH (sub_add_cancel x (a • y))).symm.trans_le (normH_add ..)

lemma neutral_numerical {x y e : Center A} (h : Terminal A g μ C n)
    (hy : read A g μ n y = 1) (hx : normH x ≤ 16) (he : normH e ≤ 2)
    (hl : 1/4 ≤ read A g μ n e) {a : ℝ}
    (hr : normH (y-a • e) ≤ δ * normH x) (hd : δ ≤ 1/64) :
    normH y ≤ 16 ∧ 1/8 ≤ a := by
  have hz : normH (y-a • e) ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_right hd (normH_nonneg x)
    linarith
  have hv := (h.center_bound (y-a • e)).2
  rw [h.read_sub,hy,abs_le] at hv
  have hq : read A g μ n e ≤ 4 :=
    (le_abs_self _).trans ((h.center_bound _).2.trans (by linarith))
  have ha : 0 ≤ a := by
    by_contra! ha
    have := mul_nonpos_of_nonpos_of_nonneg ha.le (by linarith : 0 ≤ read A g μ n e)
    linarith
  have hl' := mul_le_mul_of_nonneg_left hl ha
  have hu' := mul_le_mul_of_nonneg_left hq ha
  have h₁ : a ≤ 6 := by linarith
  have h₂ : 1/8 ≤ a := by linarith
  refine ⟨(normH_restore y e a).trans ?_,h₂⟩
  rw [abs_of_nonneg ha]
  linarith [mul_le_mul_of_nonneg_left he ha]

def change (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (w u : Center A) :=
  amp A g μ n w / amp A g μ n u

lemma change_bound (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hv : price P*ε ≤ Real.log 2)
    (w u : Center A) (hu : 1/8 ≤ amp A g μ n u) :
    |change A g μ n w u| ≤ 32 * normH w := by
  have hp : 0 < amp A g μ n u := by linarith
  rw [change,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  nlinarith [amp_bound hc he hv n w,normH_nonneg w]

set_option maxHeartbeats 1100000 in
lemma cancel_shape {x u y v e : Center A} {a b : ℝ} (hb : 0 < b) (hd : 0 ≤ δ)
    (hu : normH u ≤ 16) (hx : normH (y-a • e) ≤ δ * normH x)
    (hv : normH (v-b • e) ≤ δ * normH u) (ha : |a/b| ≤ 32 * normH x) :
    normH (y - (a/b) • v) ≤ 513 * δ * normH x := by
  have he : y - (a/b) • v = (y-a • e) - (a/b) • (v-b • e) := by
    rw [smul_sub,smul_smul,div_mul_cancel₀ _ hb.ne']; abel
  rw [he]
  refine (normH_sub ..).trans ?_
  rw [normH_smul]
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hu hd)
  refine (add_le_add hx (mul_le_mul ha hv' (normH_nonneg _) (by
    have := normH_nonneg x; positivity))).trans_eq ?_
  ring

variable (hp : ProjectionEstimate D P ε K c) (hr : D.RestBound P 10 ε b)
  (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hK : 0 ≤ K) (hb : 0 ≤ b)
  (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hv : price P*ε ≤ Real.log 2)
include hp hr hc he hK hb hs hv

theorem neutral_control (ht : ∀ i, Terminal A g μ C i) (hC : C * ε ≤ 1/4)
    (hl : loss P.L K b ε (scalingDimension ε) ≤ 1/64)
    {u : ℕ → Center A} (hi : normH (u 0) ≤ 4)
    (hstep : ∀ i, (u (i+1)).val = step A g μ (n+i) 0 (u i).val)
    (hu : ∀ i, RealMark A (u i).val ∧ read A g μ (n+i) (u i) = 1) (i : ℕ) :
    normH (u i) ≤ 16 ∧ 1/8 ≤ amp A g μ (n+i) (u i) := by
  have aux (i : ℕ) (h : normH (u i) ≤ 16) :
      normH (u (i+1)) ≤ 16 ∧ 1/8 ≤ amp A g μ (n+i) (u i) := by
    obtain ⟨e,heq,hen⟩ := shape_vector hc he hs (n+i)
    have ht' := ht (n+i+1)
    exact neutral_numerical ht' (by rw [Nat.add_assoc]; exact (hu _).2) h hen
      (shape_read hc he hv ht' hC heq)
      (step_remainder hp hr hc he hK hb (hu i).1 (hstep i) heq (Or.inl rfl)) hl
  have bound (i) : normH (u i) ≤ 16 := by
    induction i with
    | zero => linarith
    | succ i ih => exact (aux i ih).1
  exact ⟨bound i,(aux i (bound i)).2⟩

set_option maxHeartbeats 1000000 in
theorem scalar_step (src : SourceEstimate D P ε R H) (hH : 0 ≤ H)
    (sh : ShiftEstimate D P ε C) (hR : 0 ≤ R)
    {j : E3 → ℝ} (hj : Located {origin 0} j) (ht : mass j ≤ R)
    {w u W U : Center A} (hw : RealMark A w.val) (hu : RealMark A u.val)
    (hw' : W.val = step A g μ n j w.val) (hu' : U.val = step A g μ n 0 u.val)
    (hm : normH u ≤ 16) (ha : 1/8 ≤ amp A g μ n u) (a : ℝ) :
    let x := w-a • u
    let d := change A g μ n x u
    |d| ≤ 32 * normH x ∧
    normH (W - (a+d) • U) ≤
      513 * loss P.L K b ε (scalingDimension ε) * normH x +
        H * mass j * (normH x + 16*|a|) := by
  intro x d
  have hδ : 0 ≤ loss P.L K b ε (scalingDimension ε) := by
    have := A.S.small.range.1
    unfold loss; positivity
  have h₀ : mass 0 ≤ R := by simpa [mass] using hR
  obtain ⟨Y,hY⟩ := step_exists src sh hc n w (located_zero _) h₀
  obtain ⟨e,heq,_⟩ := shape_vector hc he hs n
  have hx : (Y-a • U).val = step A g μ n 0 x.val := by
    change Y.val - a • U.val = _
    rw [hY,hu',step_linear hc he]
  have he₁ := step_remainder hp hr hc he hK hb (real_sub hw hu a) hx heq (Or.inl rfl)
  have he₂ := step_remainder hp hr hc he hK hb hu hu' heq (Or.inl rfl)
  have hd := change_bound hc he hv x u ha
  have hpa : 0 < amp A g μ n u := by linarith
  have hl := cancel_shape hpa hδ hm he₁ he₂ hd
  have hsrc := step_change src hc n w W Y hw' hY hj ht hH
  have hM : normH w ≤ normH x + 16 * |a| := (normH_restore w u a).trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm (abs_nonneg a)).trans_eq (mul_comm ..)))
  have hjs : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  refine ⟨hd,?_⟩
  rw [show W - (a+d) • U = ((Y-a • U)-d • U) + (W-Y) by rw [add_smul]; abel]
  exact (normH_add ..).trans (add_le_add hl
    (hsrc.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg hH hjs))))

end
end ConformalPhi4.Limit
