import ConformalPhi4.Limit.Even

/-! (4.4) 的一步递推。剩余部分用一般源差，标量部分用同奇偶源差。
这里 u 是一直沿零源推进的单位。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C K b c H R : ℝ} {A : D.Dynamics P ε} {n : ℕ} {j : E3 → ℝ}

lemma sym_idem (u : Center A) : symPart A (symPart A u) = symPart A u := even_even _

lemma sym_parity {u : Center A} (hu : symPart A u = u) : Parity A 1 u.val := by
  have h := even_parity u
  rw [hu] at h
  exact h

private lemma sub_as_linear {V : Type} [AddCommGroup V] [Module ℝ V] (x y : V) (a : ℝ) :
    x - a • y = (1:ℝ) • x + (-a) • y := by rw [one_smul,neg_smul,sub_eq_add_neg]

lemma source_sub (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) (hj : Ward1.BC j)
    (w u : Center A) (a : ℝ) :
    step A g μ n j (w-a • u).val =
      step A g μ n j w.val - a • step A g μ n j u.val := by
  rw [sub_as_linear w u a,sub_as_linear (step A g μ n j w.val) (step A g μ n j u.val) a]
  exact sourced_linear hc he n hj w u 1 (-a)

lemma sym_change (g μ : ℝ) (n : ℕ) (w u : Center A) :
    change A g μ n (symPart A w) u = change A g μ n w u := by
  rw [change,change,even_amp]

private lemma parity_identity {V : Type} [AddCommGroup V] [Module ℝ V]
    (W y u U : V) (a d : ℝ) :
    W - (a+d) • U = ((y-a • U)-d • U) + (((W-a • u)-(y-a • U)) + a • (u-U)) := by
  rw [add_smul,smul_sub]
  abel

set_option maxHeartbeats 1300000 in
theorem parity_step
    (hp : ProjectionEstimate D P ε K c) (hr : D.RestBound P 10 ε b)
    (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hv : price P*ε ≤ Real.log 2)
    (src : SourceEstimate D P ε R H) (hH : 0 ≤ H)
    (sh : ShiftEstimate D P ε C) (hR : 0 ≤ R)
    (hj : Located {origin 0} j) (ht : mass j ≤ R)
    {w u W U : Center A} (hw : RealMark A w.val) (hu : RealMark A u.val)
    (hu₀ : symPart A u = u) (hU : symPart A U = U)
    (hw' : W.val = step A g μ n j w.val) (hu' : U.val = step A g μ n 0 u.val)
    (hm : normH u ≤ 16) (ha : 1/8 ≤ amp A g μ n u) (a : ℝ) :
    let x := w-a • u
    let d := change A g μ n x u
    |d| ≤ 32 * normH (symPart A x) ∧
    normH (symPart A (W - (a+d) • U)) ≤
      513 * loss P.L K b ε (2*scalingDimension ε) * normH (symPart A x) +
        (H * mass j * normH x + 16*H * mass j ^ 2 * |a|) := by
  intro x d
  have hδ : 0 ≤ loss P.L K b ε (2*scalingDimension ε) := by
    have := A.S.small.range.1
    unfold loss; positivity
  obtain ⟨Y,hY⟩ := step_exists src sh hc n w (located_zero _) (by simpa [mass] using hR)
  obtain ⟨V,hV⟩ := step_exists src sh hc n u hj ht
  obtain ⟨e,heq,_⟩ := shape_vector hc he hs n
  have hx : (Y-a • U).val = step A g μ n 0 x.val := by
    change Y.val - a • U.val = _
    rw [hY,hu',step_linear hc he]
  have hx' : (W-a • V).val = step A g μ n j x.val := by
    change W.val - a • V.val = _
    rw [hw',hV,source_sub hc he _ hj.1]
  have hxe := even_step (w := x) (v := Y-a • U) hc he hx
  have hre := even_real (w := x) (real_sub hw hu a)
  have h₁ := step_remainder hp hr hc he hK hb hre hxe heq (.inr ⟨even_parity x,rfl⟩)
  have h₂ := step_remainder hp hr hc he hK hb hu hu' heq (.inr ⟨sym_parity hu₀,rfl⟩)
  have hd := change_bound hc he hv (symPart A x) u ha
  have hl := cancel_shape (show 0 < amp A g μ n u by linarith) hδ hm h₁ h₂ hd
  rw [sym_change] at hd
  rw [even_amp] at hl
  have hsrc := step_change src hc n x _ _ hx' hx hj ht hH
  have hsec := even_cost src hc n u V U hu₀ hV hu' hj ht hH
  refine ⟨hd,?_⟩
  rw [parity_identity W Y V U a d,map_add]
  refine (normH_add ..).trans (add_le_add ?_ ?_)
  · rw [map_sub (symPart A) _ (d • U),map_smul,hU]
    exact hl
  · rw [map_add,map_smul]
    refine (normH_add ..).trans (add_le_add ((even_norm _).trans hsrc) ?_)
    rw [normH_smul]
    exact (mul_le_mul_of_nonneg_left (hsec.trans
      (mul_le_mul_of_nonneg_left hm (by positivity))) (abs_nonneg a)).trans_eq (by ring)

end
end ConformalPhi4.Limit
