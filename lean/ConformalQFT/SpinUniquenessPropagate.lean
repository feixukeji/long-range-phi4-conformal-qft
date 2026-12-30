import ConformalQFT.SpinUniquenessSigns

/-! A zero signed moment remains zero on insertion of any like-channel
pair. The multiplier is constructed on each two-point sign orbit. -/

namespace ConformalQFT.Lattice.Uniqueness.Replica
open MeasureTheory Set Filter Topology Griffiths Spec
noncomputable section
set_option maxHeartbeats 1500000
variable {s g m : ℝ} {D E : Finset Site} {π ρ : State}

private lemma exp_linear {G : Type} [CommGroup G] [Fintype G] {a : G}
    {X : G → ℝ} (hX : Good a X) {k M r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hm : r ≤ M)
    (hx : ∀ e, X e ^ 2 = r ^ 2) :
    Good a (fun e => Real.exp (k * X e) * (1 + k*M - k*X e)) := by
  have h0 := hr.trans hm
  rcases hr.eq_or_lt with h|h
  · subst r
    refine (Good.const (a := a) (show 0 ≤ 1 + k*M by positivity)).congr fun e => ?_
    have he : X e = 0 := by simpa using hx e
    simp [he]
  let P := Real.exp (k*r) * (1 + k*M - k*r)
  let N := Real.exp (-(k*r)) * (1 + k*M + k*r)
  have hN : 0 ≤ N := mul_nonneg (Real.exp_pos _).le (by positivity)
  have hA : 1 ≤ 1 + k*M - k*r := by linarith [mul_le_mul_of_nonneg_left hm hk.le]
  have hl : N ≤ P := by
    have he : 1 + k*M + k*r ≤ Real.exp (2*k*r) * (1 + k*M - k*r) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
        (zero_le_one.trans hA))
      linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*k*r by positivity)]
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos (-(k*r))).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add,show -(k*r)+2*k*r = k*r by ring]
  have h1 := Good.const (a := a) (div_nonneg (add_nonneg (hN.trans hl) hN)
    (by norm_num : (0:ℝ) ≤ 2))
  have h2 := Good.const (a := a) (div_nonneg (sub_nonneg.mpr hl)
    (by positivity : 0 ≤ 2*r))
  refine (h1.add (h2.mul hX)).congr fun e => ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx e) with he|he
  · rw [he,show (P+N)/2 + (P-N)/(2*r)*r = P by field_simp; ring]
  rw [he,show (P+N)/2 + (P-N)/(2*r)*(-r) = N by field_simp; ring,
    mul_neg,sub_neg_eq_add]

lemma good_damped (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ)
    {b c : Space E} (hc : ∀ i, |c i| ≤ b i) (t : PairSpace E)
    (p : Bool) (i j : E) (hk : 0 < 2*J s i j) {M : ℝ} (hm : |edge p i j t| ≤ M) :
    Good (base t) (fun e => W2 s g m b c (mix e t) *
      (1 + 2*J s i j*M - 2*J s i j*edge p i j (mix e t))) := by
  have he (e : PairSigns E) : edge p i j (mix e t)^2 = |edge p i j t|^2 := by
    rw [sq_abs]
    exact edge_sq p i j E (Finset.Subset.refl E) t e
  have good : Good (base t) (fun e => edge p i j (mix e t)) :=
    edge_good p i j E (Finset.Subset.refl E) t
  refine ((weight_deleted hs g m hc t p i j).mul
    (exp_linear good hk (abs_nonneg _) hm he)).congr fun e => ?_
  rw [← mul_assoc,mul_assoc (W2 _ _ _ _ _ _),← Real.exp_add,neg_mul,neg_add_cancel,
    Real.exp_zero,mul_one]

variable {F H : PairSpace D → ℝ}

lemma GoodTest.mul {G : PairSpace D → ℝ} (hf : GoodTest F) (hg : GoodTest G) :
    GoodTest (fun t => F t * G t) := fun _ h t => (hf _ h t).mul (hg _ h t)

lemma GoodTest.weight (hf : GoodTest F) (hh : Invariant H) (hn : ∀ t, 0 ≤ H t) :
    GoodTest (fun t => H t * F t) := by
  intro E h t
  simp_rw [hh E h t]
  exact (Good.const (hn _)).mul (hf _ h t)

lemma GoodTest.positive (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ) (hf : GoodTest F) :
    Positive s g m F := fun _ h _ _ hc t => ⟨_, (W2_good hs g m hc t).mul (hf _ h t)⟩

lemma positive_damped (hs : s ∈ Ioo (0:ℝ) 1) (g m : ℝ)
    (hf : GoodTest F) (hh : Invariant H) (hn : ∀ t, 0 ≤ H t)
    (p : Bool) (i j : D) (hk : 0 < 2 * J s i j) {M : ℝ}
    (hm : ∀ t, H t ≠ 0 → |edge p i j t| ≤ M) :
    Positive s g m (fun t => (1 + 2*J s i j*M) * (H t * F t) -
      2*J s i j * (H t * (F t * edge p i j t))) := by
  intro E h b c hc t
  refine ⟨base t,?_⟩
  by_cases ht : H (pairRead h t) = 0
  · simp only [hh E h t,ht,zero_mul,mul_zero,sub_zero]
    exact Good.const le_rfl
  let x : E := ⟨i.val,h i.property⟩
  let y : E := ⟨j.val,h j.property⟩
  have he (u : PairSpace E) : edge p i j (pairRead h u) = edge p x y u := by
    cases p <;> rfl
  have hM := hm (pairRead h t) ht
  rw [he] at hM
  refine ((good_damped hs g m hc t p x y hk hM).mul
    ((hf.weight hh hn) E h t)).congr fun e => ?_
  simp only [he,show J s x y = J s i j from rfl]
  ring

def Vanishes (π ρ : State) (F : PairSpace D → ℝ) :=
  ∀ H : PairSpace D → ℝ, Continuous H → HasCompactSupport H → Invariant H →
    (∀ t, 0 ≤ H t) → (∫ t, H t * F t ∂joint D π ρ) = 0

lemma positive_compact (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hr : Gibbs s g m ρ) (hf : Continuous F) (hc : HasCompactSupport F)
    (h : Positive s g m F) : 0 ≤ ∫ t, F t ∂joint D π ρ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact positive hs hg hp hr hf hC h

lemma insert_pair (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hr : Gibbs s g m ρ) (hf : GoodTest F) (hF : Continuous F) (hz : Vanishes π ρ F)
    (p : Bool) (i j : D) : Vanishes π ρ (fun t => F t * edge p i j t) := by
  intro H hh hc hv hn
  have := hp.choose_spec.2.1
  have := hr.1
  have hs' := basic_range hs
  have he := edge_cont p i j
  by_cases hij : i = j
  · subst j
    have ht : Invariant (fun t => H t * edge p i i t) := by
      intro E h t e
      simp only [hv E h t e,edge,← sq,channel_sq p i E h t e]
    have h := hz _ (hh.mul he) hc.mul_right ht fun t =>
      mul_nonneg (hn _) (mul_self_nonneg _)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) h
    change H t * (F t * edge p i i t) = H t * edge p i i t * F t
    ring
  have hk : 0 < 2*J s i j := mul_pos two_pos (div_pos
    ((ferromagnetic hs').1 _ (sub_ne_zero.mpr fun h => hij (Subtype.ext h))) two_pos)
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport H) from hc).exists_bound_of_continuousOn
    he.continuousOn
  have hm (t) (ht : H t ≠ 0) : |edge p i j t| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM _ (subset_tsupport _ ht)
  have h1 : Continuous (fun t => H t * F t) := hh.mul hF
  have h2 : Continuous (fun t => H t * (F t * edge p i j t)) := hh.mul (hF.mul he)
  have hc1 : HasCompactSupport (fun t => H t * F t) := hc.mul_right
  have hc2 : HasCompactSupport (fun t => H t * (F t * edge p i j t)) := hc.mul_right
  have hi := (h1.integrable_of_hasCompactSupport (μ := joint D π ρ) hc1).const_mul
    (1 + 2*J s i j*M)
  have hj := (h2.integrable_of_hasCompactSupport (μ := joint D π ρ) hc2).const_mul (2*J s i j)
  have hpos := positive_damped hs' g m hf hv hn p i j hk hm
  have h := positive_compact hs hg hp hr (F := fun t => (1 + 2*J s i j*M) * (H t * F t) -
      2*J s i j * (H t * (F t * edge p i j t)))
    ((continuous_const.mul h1).sub (continuous_const.mul h2))
    (HasCompactSupport.sub hc1.mul_left hc2.mul_left) hpos
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,hz _ hh hc hv hn,mul_zero,
    sub_nonneg] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h hk)
    (positive_compact hs hg hp hr h2 hc2
      (((hf.mul (edge_good p i j)).weight hv hn).positive hs' g m))

end
end ConformalQFT.Lattice.Uniqueness.Replica
