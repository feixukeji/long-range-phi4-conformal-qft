import ConformalQFT.SpinUniquenessMixing

/-! Decorrelation of the squares and concentration in the plus state. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths SpinTemper
open scoped BoundedContinuousFunction NNReal Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s g m R ε : ℝ} {π : State}

def cap (R x : ℝ) := (min |x| R)^2
lemma cap_nn (R x : ℝ) : 0 ≤ cap R x := sq_nonneg _
lemma cap_le (h : 0 ≤ R) (x : ℝ) : cap R x ≤ R^2 :=
  pow_le_pow_left₀ (le_min (abs_nonneg _) h) (min_le_right _ _) _
lemma cap_sq (h : 0 ≤ R) (x : ℝ) : cap R x ≤ x^2 :=
  (pow_le_pow_left₀ (le_min (abs_nonneg _) h) (min_le_left _ _) 2).trans_eq (sq_abs _)

lemma cap_lipschitz (h : 0 ≤ R) : LipschitzWith (2 * R.toNNReal) (cap R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Real.dist_eq,cap,cap,sq_sub_sq,abs_mul]
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,Real.coe_toNNReal _ h]
  rw [abs_of_nonneg (add_nonneg (le_min (abs_nonneg _) h) (le_min (abs_nonneg _) h))]
  refine mul_le_mul ?_ ((abs_min_sub_min_le_max _ _ _ _).trans ?_) (abs_nonneg _) (by positivity)
  · rw [two_mul]; exact add_le_add (min_le_right _ _) (min_le_right _ _)
  · rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
    exact abs_abs_sub_abs_le _ _

def capped (h : 0 ≤ R) (x : Site) : Spin →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun σ => cap R (σ x))
    ((cap_lipschitz h).continuous.comp (continuous_apply _)) (R^2) fun _ =>
      (Real.norm_of_nonneg (cap_nn _ _)).trans_le (cap_le h _)

lemma cross_tail (h : 0 < R) (x y : ℝ) :
    x^2 * y^2 ≤ cap R x * cap R y + (x^6 + y^6)/R^2 := by
  have ha : 0 ≤ x^6 := by positivity
  have hb : 0 ≤ y^6 := by positivity
  by_cases hx : max |x| |y| ≤ R
  · rw [cap,cap,min_eq_left (max_le_iff.mp hx).1,min_eq_left (max_le_iff.mp hx).2,sq_abs,sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  refine le_add_of_nonneg_of_le (mul_nonneg (cap_nn _ _) (cap_nn _ _)) ?_
  rw [le_div_iff₀ (by positivity)]
  let z := max |x| |y|
  have hz : R ≤ z := le_of_not_ge hx
  have hx' : x^2 ≤ z^2 := sq_le_sq.mpr ((le_max_left _ _).trans (le_abs_self _))
  have hy' : y^2 ≤ z^2 := sq_le_sq.mpr ((le_max_right _ _).trans (le_abs_self _))
  refine (mul_le_mul (mul_le_mul hx' hy' (sq_nonneg _) (sq_nonneg _))
    (pow_le_pow_left₀ h.le hz 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [show z^2*z^2*z^2 = (z^2)^3 by ring]
  rcases le_total |x| |y| with ht|ht
  · rw [show z = |y| from max_eq_right ht,sq_abs]; linarith
  · rw [show z = |x| from max_eq_left ht,sq_abs]; linarith

lemma plus_sq_mixing (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hε : 0 < ε) :
    ∃ E : Finset Site, ∀ y ∉ E, (∫ σ, sqPair 0 y σ ∂π) ≤ localSq π ^ 2 + ε := by
  have hi := plus_all (basic_range hs) hg hp
  have ht : ∀ a, MeasurePreserving (shift a) π π := plus_stationary (basic_range hs) hg hp
  have := hp.choose_spec.2.1
  let M := ∫ σ, σ 0 ^ 6 ∂π
  have hl : Tendsto (fun R : ℝ => (M+M)/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and (hl.eventually_le_const (half_pos hε))).exists
  let D : Finset Site := {0}
  let i : D := ⟨0,Finset.mem_singleton_self _⟩
  have hL : LipschitzWith 1 (fun x : Space D => x i) := LipschitzWith.eval i
  let f : Space D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => cap R (t i)) ((cap_lipschitz hR.le).continuous.comp hL.continuous) (R^2)
      fun _ => (Real.norm_of_nonneg (cap_nn _ _)).trans_le (cap_le hR.le _)
  obtain ⟨E,hE⟩ := plus_exterior hs hg hp D f ((cap_lipschitz hR.le).comp hL)
    (sq_nonneg R) (half_pos hε)
  refine ⟨E,fun y hy => ?_⟩
  let F := capped hR.le
  have hmean (z : Site) : 0 ≤ (∫ σ, F z σ ∂π) ∧ (∫ σ, F z σ ∂π) ≤ localSq π :=
    ⟨integral_nonneg fun _ => cap_nn _ _,(integral_mono ((F z).integrable _) (hi.power z 2)
      (fun _ => cap_sq hR.le _)).trans_eq (shift_power ht z 2)⟩
  have hco : (∫ σ, F 0 σ * F y σ ∂π) ≤
      (∫ σ, F 0 σ ∂π) * (∫ σ, F y σ ∂π) + ε/2 :=
    hE (F y) (fun σ t => congrArg (cap R) (show replace E σ t y = σ y from dif_neg hy))
      (fun _ => (abs_of_nonneg (cap_nn _ _)).trans_le (cap_le hR.le _))
  have hmul := mul_le_mul (hmean 0).2 (hmean y).2 (hmean y).1 (localSq_nn _)
  have hF : Integrable (fun σ => F 0 σ * F y σ) π := ((F 0)*(F y)).integrable π
  have hsum : Integrable (fun σ => σ 0 ^ 6 + σ y ^ 6) π :=
    (hi.power 0 6).add (hi.power y 6)
  have ht' := integral_mono (hi.sqPair 0 y) (hF.add (hsum.div_const (R^2)))
    (fun σ => cross_tail hR (σ 0) (σ y))
  rw [integral_add' hF (hsum.div_const _),integral_div,
    integral_add (hi.power 0 6) (hi.power y 6),shift_power ht y 6] at ht'
  unfold M at hr
  linarith only [hco,hmul,hr,ht']

lemma block_upper (hi : AllInt π) (ht : ∀ a, MeasurePreserving (shift a) π π)
    {E : Finset Site} {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ y ∉ E, (∫ σ, sqPair 0 y σ ∂π) ≤ b) (n : ℕ) :
    blockSecond π n ≤ b + (∑ z ∈ E, ∫ σ, sqPair 0 z σ ∂π) / (cube n).card := by
  let Q (z : Site) := ∫ σ, sqPair 0 z σ ∂π
  have hn (z) : 0 ≤ Q z := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq (x y : Site) : (∫ σ, sqPair x y σ ∂π) = Q (y-x) := by
    have h := integral_map (μ := π) (ht x).measurable.aemeasurable
      (f := sqPair 0 (y-x)) (Continuous.aestronglyMeasurable (by unfold sqPair; fun_prop))
    rw [(ht x).map_eq] at h
    simpa only [sqPair,shift,zero_add,sub_add_cancel,Q] using h.symm
  let N := ((cube n).card:ℝ)
  let C := ∑ z ∈ E, Q z
  have hr (x : Site) : (∑ y : cube n, Q (y.val-x)) ≤ N*b + C := by
    let A := (cube n).image (· - x)
    have hcard : A.card = (cube n).card :=
      Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    rw [Finset.sum_coe_sort (cube n) (fun y => Q (y-x)),
      ← Finset.sum_image (f := Q) (show Set.InjOn (· - x) ↑(cube n) from
        fun _ _ _ _ h => sub_left_inj.mp h)]
    change ∑ z ∈ A, Q z ≤ _
    rw [← Finset.sum_inter_add_sum_sdiff A E Q,add_comm]
    refine add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun z _ _ => hn z)
    refine (Finset.sum_le_sum fun z hz => he z (Finset.mem_sdiff.mp hz).2).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card
      Finset.sdiff_subset).trans_eq hcard)) hb
  rw [blockSecond,second_eq hi,Fintype.card_coe]
  simp_rw [hq,sub_zero]
  have hp : 0 < N := cube_pos _
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => hr (i : cube n).val) (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe]
  change (cube n).card • (N*b+C) / N^2 = b+C/N
  rw [nsmul_eq_mul]
  change N*(N*b+C)/N^2 = _
  field_simp

theorem plus_concentration (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π) :
    Tendsto (blockSecond π) atTop (𝓝 (localSq π ^ 2)) := by
  have := hp.choose_spec.2.1
  have hi := plus_all (basic_range hs) hg hp
  have ht : ∀ a, MeasurePreserving (shift a) π π := plus_stationary (basic_range hs) hg hp
  refine tendsto_order.mpr ⟨fun b h => Eventually.of_forall fun n =>
    h.trans_le (block_lower hi ht n),fun b h => ?_⟩
  let δ := (b-localSq π ^ 2)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr h)
  obtain ⟨E,hE⟩ := plus_sq_mixing hs hg hp hd
  have hu : Tendsto (fun n => (∑ z ∈ E, ∫ σ, sqPair 0 z σ ∂π) / (cube n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop cube_top
  filter_upwards [hu.eventually_lt_const hd] with n hn
  refine (block_upper hi ht (add_nonneg (sq_nonneg _) hd.le) hE n).trans_lt ?_
  unfold δ at *
  linarith

end
end ConformalQFT.Lattice.Uniqueness
