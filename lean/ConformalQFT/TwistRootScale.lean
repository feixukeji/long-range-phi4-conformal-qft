import ConformalQFT.TwistRootLift

/-! The reference changes at every blocking. At the next step the line
radius and the weight base grow by at most two. For the latter, put the
factor of two per site into the fibre loss in the numerical tree sum. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (RootBound Supported Pol shortPart latticeBase fibreLoss fluctCost stepCost)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] Dg Volume.fibreLoss
local instance (priority := high) scaleEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {x G p A D : ℝ}

lemma next_power {s : Stage} (hs : s.Range G) {r : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) 0) :
    s.next.x ^ r ≤ 2 * s.x ^ r := by
  have hx := hs.2.2.2.2.2.2.2.1
  change (s.x*s.r)^r ≤ _
  rw [Real.mul_rpow hx.le hs.rpos.le,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le r)
  have hp : 0 < (3/4:ℝ) := by norm_num
  refine (Real.rpow_le_rpow_of_nonpos hp hs.rate_mem.1 hr.2).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_ge hp (by norm_num) hr.1).trans (by norm_num)

lemma next_radius {s : Stage} (hs : s.Range G) : s.next.h ≤ 2 * s.h := by
  change s.c * s.next.x ^ (-(1/4):ℝ) ≤ 2 * (s.c * s.x ^ (-(1/4):ℝ))
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (next_power hs (by norm_num)) hs.2.2.1.le

lemma next_base {s : Stage} (hs : s.Range G) : latticeBase s.next.x ≤ 2 * latticeBase s.x :=
  next_power hs (by norm_num)

def discounted (k : Pol a ℝ) : Pol a ℝ := fun Y => (1/2:ℝ)^Y.card * k Y

lemma discount_bound {r m : ℝ} {k : Pol a ℝ} (hk : RootBound r k m) :
    RootBound (2*r) (discounted k) m := by
  have h' : RootBound (2*r*(1/2)) k m := by rwa [show 2*r*(1/2) = r by ring]
  exact h'.factor (by norm_num)

lemma discount_short {r m : ℝ} {k : Pol a ℝ} (hk : RootBound r (shortPart k) m) :
    RootBound (2*r) (shortPart (discounted k)) m := by
  have he : shortPart (discounted k) = discounted (shortPart k) := by
    funext Y
    simp only [discounted,shortPart,mul_ite,mul_zero]
  rw [he]
  exact discount_bound hk

omit [NeZero a] in
lemma discount_support {k : Pol a ℝ} (hk : Supported k) : Supported (discounted k) := by
  intro Y hy
  rw [discounted,hk _ hy,mul_zero]

lemma discount_eq [NeZero L] (k : Pol (a*L) ℝ) (p r : ℝ) :
    stepCost a L (2*fibreLoss L) (p/2) r (discounted k) =
      stepCost a L (fibreLoss L) p r k := by
  have h : fluctCost a L (2*fibreLoss L) (p/2) (discounted k) = fluctCost a L (fibreLoss L) p k := by
    unfold fluctCost
    congr 1
    funext z
    cases z with
    | inl Y =>
      simp only [Sum.elim_inl,discounted,← mul_assoc,← mul_pow,
        show 2*fibreLoss L*(1/2) = fibreLoss L by ring]
    | inr i => simp only [Sum.elim_inr]; ring
  rw [Volume.stepCost,Volume.stepCost,h]

def smallBudget (D A x : ℝ) :=
  latticeBase x ^ 2 * (D*x^(1/2:ℝ)) + latticeBase x ^ 8 * (A*x^(3/4-ηB))

lemma small_nn (hD : 0 < D) (hA : 0 < A) (hx : 0 < x) : 0 ≤ smallBudget D A x := by
  unfold smallBudget
  positivity

omit [NeZero a] in
lemma short_plain (hL : 1 ≤ L) (k : Pol a ℝ) (hn : ∀ Y, 0 ≤ k Y)
    (T : Finset (Finset (Volume.Site a))) :
    (∑ Y ∈ T, k Y) ≤ ∑ Y ∈ T, ((L:ℝ)^5)^Y.card*k Y := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  exact sum_le_sum fun Y _ => le_mul_of_one_le_left (hn Y) (one_le_pow₀ (one_le_pow₀ hl))

lemma small_roots (ha : 29 ≤ a) (hL : 1 ≤ L) (hx : x ∈ Set.Ioc (0:ℝ) 1)
    {k : Pol a ℝ} (hs : Supported k) (hn : ∀ Y, 0 ≤ k Y)
    (h₁ : ∀ i, shortSum L k i ≤ D*x^(1/2:ℝ)) (h₂ : ∀ i, tailSum L k i ≤ A*x^(3/4-ηB)) :
    RootBound (latticeBase x) (shortPart k) (smallBudget D A x) := by
  let r := latticeBase x
  have hr := Volume.latticeBase_one hx.1 hx.2
  have hr' : 0 ≤ r := zero_le_one.trans hr
  refine ⟨fun X => by unfold shortPart; split <;> [exact hn _; exact le_rfl],fun i => ?_⟩
  rw [Volume.short_restrict_sum (by omega) hs]
  let S := Volume.shortAt a (Volume.rep i)
  let T := S.filter (fun Y => Y.card ≤ 8)
  have hlow : (∑ Y ∈ T.filter (fun Y => Y.card ≤ 2), k Y) ≤ D*x^(1/2:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ T).trans (filter_subset _ S))
      (fun _ _ _ => hn _)).trans ((short_plain hL k hn S).trans (h₁ i))
  have hhigh : (∑ Y ∈ T.filter (fun Y => ¬ Y.card ≤ 2), k Y) ≤ A*x^(3/4-ηB) := by
    refine le_trans ?_ ((short_plain hL k hn (S.filter (fun Y => 3 ≤ Y.card))).trans (h₂ i))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hn _)
    intro Y hY
    obtain ⟨hy,hy'⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,by omega⟩
  rw [← sum_filter_add_sum_filter_not T (fun Y => Y.card ≤ 2)]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (pow_nonneg hr' 2)))
    (le_trans ?_ (mul_le_mul_of_nonneg_left hhigh (pow_nonneg hr' 8)))
  · rw [mul_sum]
    exact sum_le_sum fun Y hy => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hr (mem_filter.mp hy).2) (hn Y)
  rw [mul_sum]
  exact sum_le_sum fun Y hy => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (mem_filter.mp (mem_filter.mp hy).1).2) (hn Y)

end
end ConformalQFT.Lattice.Mesh.Quotient
