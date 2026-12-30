import ConformalPhi4.Limit.Initial

/-! 零场求值与有源初始若干步。常数可随这些步的数目增长。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ R M c C T : ℝ} {A : D.Dynamics P ε} {B : Finset Blk}
  {k : Family A} {f : Test} {j : E3 → ℝ} {w : Data A} {i r : ℕ}

lemma pinned (hb : IsPoly P.L 0 B) (hw : AtMark A 0 B w)
    (ht : 0 ≤ T) (hc : Volume.star A 0 0 w ≤ ENNReal.ofReal T) :
    Summable (fun X => 2^X.card * ‖w X 0‖) ∧ ∑' X, 2^X.card * ‖w X 0‖ ≤ T := by
  obtain ⟨x,hx⟩ := hb.1.1
  let u := fun X => ‖w X 0‖
  have hn : polymerNorm P.L 0 0 (fun X => ENNReal.ofReal |u X|) ≤ ENNReal.ofReal T := by
    refine (polymerNorm_mono_poly (v := fun X => zeroFieldNorm A.S.rg.t (w X)) ?_).trans hc
    exact fun X _ => by rw [show |u X| = ‖w X 0‖ from abs_of_nonneg (norm_nonneg _)]; exact value_le_zero _ _
  have hp (X) (h : u X ≠ 0) : IsPoly P.L 0 X ∧ x ∈ X := by
    constructor
    · exact by_contra fun he => h (by simp [u,hw.1 X he])
    · exact by_contra fun he => h (by simp [u,hw.2.1 X (fun hs => he (hs hx))])
  have hl : 2 ≤ (P.L:ℝ)^5 := (by norm_num : (2:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  have h (s : Finset (Finset Blk)) : ∑ X ∈ s, 2^X.card * ‖w X 0‖ ≤ T := by
    let V := insert x ((s.biUnion id).filter (fun y => y.lev = 0))
    have hv : Layer V := fun y hy => (mem_insert.mp hy).elim
      (fun he => he.symm ▸ hb.2 x hx) (fun he => (mem_filter.mp he).2)
    have hs := finite_pinned ht hn hv (fun X he => by_contra fun h => he (hp X h).1.1)
      (mem_insert_self x _)
    simp only [u,abs_norm] at hs
    rw [← sum_filter_of_ne (p := fun X => u X ≠ 0) (by
      intro X _ h h'
      exact h (mul_eq_zero_of_right _ h'))]
    refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le_two hl X.card) (norm_nonneg _)) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun X _ _ => by positivity)) hs
    intro X hX
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(hp X h₂).2⟩
    exact fun y hy => mem_insert_of_mem (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨X,h₁,hy⟩,(hp X h₂).1.2 y hy⟩)
  exact ⟨summable_of_sum_le (fun _ => by positivity) h,
    Real.tsum_le_of_sum_le (fun _ => by positivity) h⟩

theorem Terminal.evaluate (h : Terminal A g μ C i) (hb : IsPoly P.L 0 B) (hw : AtMark A 0 B w)
    (ht : 0 ≤ T) (hc : Volume.star A 0 0 w ≤ ENNReal.ofReal T) :
    Summable (fun X => w X 0 * hole A g μ i X) ∧ ‖terminal A g μ i w‖ ≤ T := by
  obtain ⟨hs,hu⟩ := pinned hb hw ht hc
  have hl (X) : ‖w X 0 * hole A g μ i X‖ ≤ 2^X.card * ‖w X 0‖ := by
    by_cases hx : IsPoly P.L 0 X
    · rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h.bound X hx.2) (norm_nonneg _)
    simp [hw.1 _ hx]
  have hv := hs.of_norm_bounded hl
  exact ⟨hv,(norm_tsum_le_tsum_norm hv.norm).trans ((hv.norm.tsum_le_tsum hl hs).trans hu)⟩

lemma large_add {u v : Data A} (ru : ∀ X, Regular (u X)) (rv : ∀ X, Regular (v X)) :
    large A 1 0 P.κ (u+v) ≤ large A 1 0 P.κ u + large A 1 0 P.κ v := by
  unfold large globalFieldNorm
  refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
  intro X _
  obtain ⟨U,hU⟩ := ru X
  obtain ⟨V,hV⟩ := rv X
  simp only [Pi.add_apply,← hU,← hV]
  exact fieldNorm_add_le _ _ U V

lemma full_step (src : SourceEstimate D P ε R C) (sh : ShiftEstimate D P ε c)
    (hc : A.Critical g μ) (n : ℕ) (hk : Volume.Input A (2*P.κ) B k)
    (hj : Located B j) (ht : mass j ≤ R) (hC : 0 ≤ C) (hc' : 0 ≤ c) :
    large A 0 0 P.κ (relabelRemainder P.L 0 1 (oneMark A g μ n j (values k))) ≤
      ENNReal.ofReal (C * R + c) * large A 0 0 (2*P.κ) (values k) := by
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  have h := src A g μ hc n _ (Or.inr rfl) B k hk
  obtain ⟨hw,he,_⟩ := h j hj ht
  have hv := (h 0 (located_zero _) (by simpa [mass] using hm.trans ht)).1
  have hu := sh A g μ hc n B k hk
  have hr (X) (_ : IsPoly P.L 1 X) : ContDiff ℝ 9 (oneMark A g μ n j (values k) X) := by
    obtain ⟨U,hU⟩ := hw.2.2 X
    rw [← hU]; exact U.smooth
  unfold large
  rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hr,
    ENNReal.ofReal_add (mul_nonneg hC (hm.trans ht)) hc',add_mul]
  have ha := large_add (u := oneMark A g μ n j (values k) - oneMark A g μ n 0 (values k))
    (v := oneMark A g μ n 0 (values k)) (fun X => (hw.2.2 X).sub (hv.2.2 X)) hv.2.2
  rw [sub_add_cancel] at ha
  exact ha.trans (add_le_add (he.1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht hC)) zero_le)) hu.1)

theorem finite_steps (src : SourceEstimate D P ε R C) (sh : ShiftEstimate D P ε c)
    (hc : A.Critical g μ) (n : ℕ) (hk : Volume.Input A (2*P.κ) B k)
    (hj : Located B j) (ht : mass j ≤ R) (hC : 0 ≤ C) (hc' : 0 ≤ c) (i : ℕ) :
    large A 0 0 (if i = 0 then 2*P.κ else P.κ) (propagate A g μ n j (values k) i) ≤
      ENNReal.ofReal (C * R + c)^i * large A 0 0 (2*P.κ) (values k) := by
  induction i with
  | zero => simp [propagate]
  | succ i ih =>
    obtain ⟨u,hu,hi⟩ := propagate_input src sh hc n hk hj ht i
    have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
    have hd : 0 ≤ scalingDimension ε := by linarith [dim_lower A]
    have ht' : mass (sourceAt P.L (scalingDimension ε) j i) ≤ R := by
      rw [sourceAt_mass P.odd.pos]
      exact (mul_le_of_le_one_left hm (pow_le_one₀ (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (neg_nonpos.mpr hd)))).trans ht
    have hv : Volume.Input A (2*P.κ) (regionAt P.L B i) u := by
      split_ifs at hi
      · exact hi
      · exact hi.enlarged
    rw [propagate,← hu,if_neg (Nat.succ_ne_zero i),pow_succ',mul_assoc]
    rw [← hu] at ih
    refine (full_step src sh hc (n+i) hv (hj.iterate P.odd _ i) ht' hC hc').trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ ih) zero_le)
    apply large_anti
    split <;> linarith [P.κp]

theorem run_evaluate (src : SourceEstimate D P ε T C) (sh : ShiftEstimate D P ε c)
    (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (n m : ℕ) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (ht : mass (f ∘ euclid) ≤ T) (hC : 0 ≤ C) (hc' : 0 ≤ c)
    {b : ℝ} (hend : Terminal A g μ b (n+m)) :
    let w := run A g μ n (blocks r) f (offset A n f) m
    Summable (fun X => w X 0 * hole A g μ (n+m) X) ∧
      ‖terminal A g μ (n+m) w‖ ≤ (C*T+c)^m * initialCost A M r := by
  obtain ⟨k,hk,hi,hv⟩ := shifted_unit hc he hs n hf hr
  have hj := (encloses_blocks hr hf.1).located hf.compact
  obtain ⟨u,hu,hw⟩ := propagate_input src sh hc n hi hj ht m
  have hnt : 0 ≤ T := (integral_nonneg (fun _ => abs_nonneg _)).trans ht
  have hni : 0 ≤ initialCost A M r := by unfold initialCost shiftCost unitCost; positivity
  have hnc := add_nonneg (mul_nonneg hC hnt) hc'
  dsimp only [run]
  rw [← hk,← hu]
  refine hend.evaluate hw.1 hw.2.1 (by positivity) ?_
  rw [ENNReal.ofReal_mul (pow_nonneg hnc _),ENNReal.ofReal_pow hnc]
  refine (star_le_large A hs _ (if m = 0 then 2*P.κ else P.κ)).trans ?_
  rw [hu]
  exact (finite_steps src sh hc n hi hj ht hC hc' m).trans (mul_le_mul_of_nonneg_left hv zero_le)

end
end ConformalPhi4.Limit
