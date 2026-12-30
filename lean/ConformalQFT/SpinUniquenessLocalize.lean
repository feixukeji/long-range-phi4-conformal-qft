import ConformalQFT.SpinUniquenessPropagate

/-! Compact invariant cutoffs and localization of the diagonal second
moment identity. -/

namespace ConformalQFT.Lattice.Uniqueness.Replica
open MeasureTheory Set Filter Topology Griffiths SpinTemper
noncomputable section
set_option maxHeartbeats 1500000
variable {s g m : ℝ} {D : Finset Site} {π ρ : State} {F H : PairSpace D → ℝ}

def sizeSq (t : PairSpace D) := ∑ i, (U i t ^ 2 + V i t ^ 2)

def cutoff (D : Finset Site) (n : ℕ) (t : PairSpace D) :=
  max 0 (min 1 ((n:ℝ)+1-sizeSq t))

lemma cutoff_cont (D : Finset Site) (n : ℕ) : Continuous (cutoff D n) :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_finsetSum _ fun i _ => ((U_cont i).pow 2).add ((V_cont i).pow 2))))

lemma cutoff_compact (D : Finset Site) (n : ℕ) : HasCompactSupport (cutoff D n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : PairSpace D) ((n:ℝ)+2)) ?_
  intro t ht
  have hn : 0 ≤ (n:ℝ)+2 := by positivity
  have h : (n:ℝ)+1 ≤ sizeSq t := by
    by_contra! h
    have hi (i : D) : (t.1 i)^2 + (t.2 i)^2 ≤ 2*((n:ℝ)+1) := by
      have hl : U i t ^ 2 + V i t ^ 2 ≤ sizeSq t := Finset.single_le_sum
        (f := fun j => U j t ^ 2 + V j t ^ 2)
        (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ _)
      have he := hl.trans h.le
      rw [U_eq,V_eq] at he
      linarith
    apply ht
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_)
      ((pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_)
    all_goals
      rw [Real.norm_eq_abs]
      apply le_of_sq_le_sq _ hn
      rw [sq_abs]
      nlinarith [hi i, Nat.cast_nonneg (α := ℝ) n,sq_nonneg (t.1 i),sq_nonneg (t.2 i)]
  exact max_eq_left (min_le_of_right_le (sub_nonpos.mpr h))

lemma cutoff_mem (D : Finset Site) (n : ℕ) (t : PairSpace D) : cutoff D n t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma cutoff_inv (D : Finset Site) (n : ℕ) : Invariant (cutoff D n) := by
  intro E h t e
  have he : sizeSq (pairRead h (mix e t)) = sizeSq (pairRead h t) :=
    Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (U_square i E h t e) (V_square i E h t e)
  rw [cutoff,cutoff,he]

lemma cutoff_limit (t : PairSpace D) : Tendsto (fun n => cutoff D n t) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (sizeSq t)] with n hn
  rw [cutoff,min_eq_left (by linarith : (1:ℝ) ≤ n+1-sizeSq t),max_eq_right zero_le_one]

lemma cutoff_integral {μ : Measure (PairSpace D)} (hf : Integrable F μ) :
    Tendsto (fun n => ∫ t, cutoff D n t * F t ∂μ) atTop (𝓝 (∫ t, F t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => ‖F t‖)
    (fun n => (cutoff_cont D n).aestronglyMeasurable.mul hf.1) hf.norm
    (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (cutoff_mem _ _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_mem _ _ _).2
  simpa only [one_mul] using (cutoff_limit t).mul_const (F t)

lemma positive_weighted (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hr : Gibbs s g m ρ)
    (hf : GoodTest F) (hc : Continuous F) (hi : Integrable F (joint D π ρ)) :
    0 ≤ ∫ t, F t ∂joint D π ρ := by
  refine ge_of_tendsto (cutoff_integral hi) (Eventually.of_forall fun n => ?_)
  exact positive_compact hs hg hp hr ((cutoff_cont D n).mul hc) (cutoff_compact D n).mul_right
    ((hf.weight (cutoff_inv _ _) (fun _ => (cutoff_mem _ _ _).1)).positive (basic_range hs) _ _)

lemma localize (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π) (hr : Gibbs s g m ρ)
    (hf : GoodTest F) (hc : Continuous F) (hi : Integrable F (joint D π ρ))
    (hz : (∫ t, F t ∂joint D π ρ) = 0) : Vanishes π ρ F := by
  intro H hH hsH hv hn
  have := hp.choose_spec.2.1
  have := hr.1
  obtain ⟨C,hC⟩ := hsH.exists_bound_of_continuous hH
  have hl (t) : 0 ≤ C - H t := sub_nonneg.mpr
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hC _)))
  have hj : Integrable (fun t => H t * F t) (joint D π ρ) :=
    (hH.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hsH)
  have hG : GoodTest (fun t => C * F t - H t * F t) := by
    intro E h t
    simp_rw [← sub_mul,hv E h t]
    exact (Good.const (hl _)).mul (hf _ h t)
  have h := positive_weighted hs hg hp hr hG
    ((continuous_const.mul hc).sub (hH.mul hc)) ((hi.const_mul _).sub hj)
  rw [integral_sub (hi.const_mul _) hj,integral_const_mul,hz,mul_zero,sub_nonneg] at h
  exact le_antisymm h (positive_weighted hs hg hp hr (hf.weight hv hn) (hH.mul hc) hj)

def diagonal (i : D) (t : PairSpace D) := U i t * V i t

lemma diagonal_eq (i : D) (t : PairSpace D) :
    diagonal i t = ((t.1 i)^2 - (t.2 i)^2) / 4 := by rw [diagonal,U_eq,V_eq]; ring

lemma diagonal_good (i : D) : GoodTest (diagonal i) := (U_good i).mul (V_good i)

lemma diagonal_cont (i : D) : Continuous (diagonal i) := (U_cont _).mul (V_cont _)

lemma diagonal_expected [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hi : AllInt π) (hj : AllInt ρ) (ht : ∀ a, MeasurePreserving (shift a) π π)
    (hu : ∀ a, MeasurePreserving (shift a) ρ ρ) (i : D) :
    Integrable (diagonal i) (joint D π ρ) ∧
      (∫ t, diagonal i t ∂joint D π ρ) = (localSq π - localSq ρ) / 4 := by
  let f (x : Space D) := x i ^ 2
  have hf : Continuous f := (continuous_apply _).pow _
  have he (μ : State) (h : AllInt μ) (ht' : ∀ a, MeasurePreserving (shift a) μ μ) :
      Integrable f (project D μ) ∧ (∫ x, f x ∂project D μ) = localSq μ := by
    rw [project,integrable_map_measure hf.aestronglyMeasurable (proj_meas _).aemeasurable,
      integral_map (proj_meas _).aemeasurable hf.aestronglyMeasurable]
    exact ⟨h.power i.val 2,shift_power ht' i.val 2⟩
  obtain ⟨h1,e1⟩ := he π hi ht
  obtain ⟨h2,e2⟩ := he ρ hj hu
  have hL := h1.comp_fst (project D ρ)
  have hR := h2.comp_snd (project D π)
  have hdiag : diagonal i = fun t => (f t.1 - f t.2)/4 := funext (diagonal_eq i)
  rw [hdiag,joint]
  refine ⟨(hL.sub hR).div_const _,?_⟩
  rw [integral_div,integral_sub hL hR,integral_fun_fst,integral_fun_snd,
    probReal_univ,probReal_univ,one_smul,one_smul,e1,e2]

end
end ConformalQFT.Lattice.Uniqueness.Replica
