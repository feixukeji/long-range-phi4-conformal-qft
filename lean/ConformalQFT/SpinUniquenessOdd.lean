import ConformalQFT.SpinUniquenessLocalize

/-! Vanishing with an odd number of half-sums and an odd number of
half-differences. The diagonal set of two independent copies has zero
measure, including for an arbitrary tempered second copy. -/

namespace ConformalQFT.Lattice.Uniqueness.Replica
open MeasureTheory Set Filter Topology Griffiths SpinTemper
noncomputable section
set_option maxHeartbeats 1400000
variable {s g m : ℝ} {D : Finset Site} {π ρ : State}

lemma unequal [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hr : Tempered ρ) (i : D) : ∀ᵐ t ∂joint D π ρ, V i t ≠ 0 := by
  have hm : MeasurableSet {t | V i t ≠ 0} :=
    (isClosed_eq (V_cont i) (continuous_const (y := (0:ℝ)))).measurableSet.compl
  rw [joint,Measure.ae_prod_iff_ae_ae hm]
  refine ae_of_all _ fun x => ?_
  have ht : (project D ρ) {y | y i = x i} = 0 := by
    apply hr.1 D
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null (fun _ : D => (volume : Measure ℝ)) (i := i)
      (measure_singleton (x i))
  filter_upwards [compl_mem_ae_iff.mpr ht] with y hy
  rw [V_eq]
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hy)) two_ne_zero

lemma unweight [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hr : Tempered ρ) (i : D) {F : PairSpace D → ℝ} (hf : Continuous F)
    (hz : Vanishes π ρ (fun t => V i t ^ 2 * F t)) : Vanishes π ρ F := by
  intro H hc hH hv hn
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hp (n) : 0 < r n := by unfold r; positivity
  let Y (t : PairSpace D) := V i t ^ 2
  have hY : Continuous Y := (V_cont i).pow _
  have hy (t) : 0 ≤ Y t := sq_nonneg _
  let A (n : ℕ) (t : PairSpace D) := (Y t / (Y t + r n)) * (H t * F t)
  have hd (n) (t) : 0 < Y t + r n := add_pos_of_nonneg_of_pos (hy t) (hp n)
  have ha (n) : Continuous (A n) :=
    (hY.div (hY.add continuous_const) (fun t => (hd n t).ne')).mul (hc.mul hf)
  have hi : Integrable (fun t => H t * F t) (joint D π ρ) :=
    (hc.mul hf).integrable_of_hasCompactSupport hH.mul_right
  have he (n : ℕ) : (∫ t, A n t ∂joint D π ρ) = 0 := by
    let B (t : PairSpace D) := H t * (Y t + r n)⁻¹
    have hc' : Continuous B := hc.mul ((hY.add continuous_const).inv₀ fun t => (hd n t).ne')
    have hv' : Invariant B := by
      intro E h t e
      simp only [B,Y,hv E h t e,V_square i E h t e]
    have hh := hz B hc' hH.mul_right hv' (fun t => mul_nonneg (hn _) (inv_nonneg.mpr (hd n t).le))
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) hh
    simp only [A,B,Y,div_eq_mul_inv]
    ring
  have ht : Tendsto (fun n => ∫ t, A n t ∂joint D π ρ) atTop
      (𝓝 (∫ t, H t * F t ∂joint D π ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖H t * F t‖)
      (fun n => (ha n).aestronglyMeasurable) hi.norm (fun n => ae_of_all _ fun t => ?_) ?_
    · unfold A
      rw [norm_mul,Real.norm_of_nonneg (div_nonneg (hy _) (hd n t).le)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one (hd _ _)).mpr (le_add_of_nonneg_right (hp _).le))
    filter_upwards [unequal (π := π) hr i] with t ht
    have hr' : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht' : Y t ≠ 0 := pow_ne_zero _ ht
    have hu := hr'.const_add (Y t)
    rw [add_zero] at hu
    simpa only [A,Pi.div_apply,div_self ht',one_mul] using
      ((tendsto_const_nhds (x := Y t)).div hu ht').mul_const (H t * F t)
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma basic_zero (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hr : Gibbs s g m ρ) (hi : AllInt ρ)
    (ht : ∀ a, MeasurePreserving (shift a) ρ ρ) (i : D) :
    Vanishes π ρ (diagonal i) := by
  have := hp.choose_spec.2.1
  have := hr.1
  have hs' := basic_range hs
  obtain ⟨P,hP⟩ := free_exists hs' hg m
  have hle := (plus_free_square hs hg hp hP).trans_le (free_minimum hs hg hP hr ht hi)
  obtain ⟨hI,he⟩ := diagonal_expected (plus_all hs' hg hp) hi (plus_stationary hs' hg hp) ht i
  have hn := positive_weighted hs hg hp hr (diagonal_good i) (diagonal_cont i) hI
  exact localize hs hg hp hr (diagonal_good i) (diagonal_cont i) hI
    (le_antisymm (by linarith only [he,hle]) hn)

lemma cross_zero (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hr : Gibbs s g m ρ) (hi : AllInt ρ)
    (ht : ∀ a, MeasurePreserving (shift a) ρ ρ) (i j : D) :
    Vanishes π ρ (fun t => U i t * V j t) := by
  have := hp.choose_spec.2.1
  have := hr.1
  refine unweight hr.2.1 i ((U_cont i).mul (V_cont j)) ?_
  have hz := insert_pair hs hg hp hr (diagonal_good i) (diagonal_cont i)
    (basic_zero hs hg hp hr hi ht i) false i j
  convert! hz using 1
  funext t
  simp [diagonal,edge,channel]
  ring

variable {ι : Type} [DecidableEq ι]

lemma add_even (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hr : Gibbs s g m ρ)
    {F : PairSpace D → ℝ} (hf : GoodTest F) (hc : Continuous F) (hz : Vanishes π ρ F)
    (p : Bool) (x : ι → D) (S : Finset ι) (he : Even S.card) :
    Vanishes π ρ (fun t => F t * ∏ i ∈ S, channel p (x i) t) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simpa only [Finset.prod_empty,mul_one] using hz
    obtain ⟨k,hk⟩ := he
    have hne := Finset.card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
    have hi' := Finset.card_erase_add_one hi
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by omega)
    let T := (S.erase i).erase j
    have hTe : Even T.card := by
      unfold T
      have hj' := Finset.card_erase_add_one hj
      exact ⟨k-1,by omega⟩
    have hl := ih T (lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi)) hTe
    let G := fun t => F t * ∏ k ∈ T, channel p (x k) t
    have hg' : GoodTest G := hf.mul (fun E h t =>
      Good.prod T (fun i e => channel p (x i) (pairRead h (mix e t)))
        (fun i => channel_good p (x i) E h t))
    have hc' : Continuous G := hc.mul (continuous_finsetProd _ fun i _ => channel_cont _ _)
    have hr' := insert_pair hs hg hp hr hg' hc' hl p (x i) (x j)
    convert! hr' using 1
    funext t
    rw [← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase (S.erase i) _ hj]
    unfold G edge T
    ring

theorem odd_zero (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g)
    (hp : Plus s g m π) (hr : Gibbs s g m ρ) (hi : AllInt ρ)
    (ht : ∀ a, MeasurePreserving (shift a) ρ ρ)
    (x : ι → D) (A B : Finset ι) (ha : Odd A.card) (hb : Odd B.card) :
    Vanishes π ρ (fun t => (∏ i ∈ A, U (x i) t) * ∏ i ∈ B, V (x i) t) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  obtain ⟨i,hia⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,hjb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have hae : Even (A.erase i).card := ⟨k,by have := Finset.card_erase_add_one hia; omega⟩
  have hbe : Even (B.erase j).card := ⟨l,by have := Finset.card_erase_add_one hjb; omega⟩
  have h1 := (U_good (x i)).mul (V_good (x j))
  have h2 := (U_cont (x i)).mul (V_cont (x j))
  have h3 := add_even hs hg hp hr h1 h2 (cross_zero hs hg hp hr hi ht (x i) (x j))
    true x _ hae
  have h4 := h1.mul (G := fun t => ∏ m ∈ A.erase i, channel true (x m) t) (fun E h t =>
    Good.prod _ (fun m e => channel true (x m) (pairRead h (mix e t)))
      (fun m => channel_good true (x m) E h t))
  have h5 := add_even hs hg hp hr h4
    (h2.mul (continuous_finsetProd _ fun _ _ => channel_cont _ _)) h3 false x _ hbe
  convert! h5 using 1
  funext t
  rw [← Finset.mul_prod_erase _ _ hia,← Finset.mul_prod_erase B _ hjb]
  simp only [channel,if_true,Bool.false_eq_true,if_false]
  ring

end
end ConformalQFT.Lattice.Uniqueness.Replica
