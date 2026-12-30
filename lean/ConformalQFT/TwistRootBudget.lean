import ConformalQFT.TwistRootScale

/-! Winding polymers. The spare factor in the covering bound pays the
fixed loss `2^9` for changing the differentiation radius. All the other
terms in the step budget tend to zero with the current reference coupling. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (RootBound Supported Pol latticeBase fibreLoss loadFactor fluctBudget smallCost
  diskRate reserve base_power)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
attribute [local irreducible] Dg Volume.fibreLoss

def spare (L : ℕ) := 2^9 * reserve L

lemma spare_one (L : ℕ) : 1 ≤ spare L :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (Volume.reserve_one _)

def budget (L : ℕ) (A D P r x : ℝ) :=
  fluctBudget L (2*latticeBase x) (2*fibreLoss L) (P*x^(1/4:ℝ)/2) (1/54)
    (smallBudget D A x) (spare L) + 2*smallCost L (2*latticeBase x) (diskRate (r*x⁻¹))

lemma disk_limit (L : ℕ) (r : ℝ) :
    Tendsto (fun x : ℝ => smallCost L (2*latticeBase x) (diskRate (r*x⁻¹))) (𝓝[>] 0) (𝓝 0) := by
  let Q := 10*4^8*(2/r)
  let M := 2*2*Real.exp 1*Real.exp 1
  have h := (base_power 8 1 (by norm_num) Q).const_mul ((Dg L:ℝ)*M^8)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold smallCost diskRate M Q
  dsimp only
  rw [Real.rpow_one,div_mul_eq_div_div,div_inv_eq_mul]
  simp only [mul_pow]
  ring

lemma budget_small (L : ℕ) (A D P r : ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), budget L A D P r x ≤ (1/54)/2^9 := by
  let c := loadFactor (2*fibreLoss L)
  have h₀ : Tendsto (smallBudget D A) (𝓝[>] 0) (𝓝 0) := by
    unfold smallBudget
    simpa only [zero_add] using
      (base_power 2 (1/2) (by norm_num) D).add (base_power 8 (3/4-ηB) (by norm_num [ηB]) A)
  have h₁ := h₀.const_mul (c^8)
  have h₂ := (base_power 1 (1/4) (by norm_num) P).const_mul c
  have h₃ := ((h₁.add_const ((spare L)⁻¹*(1/54))).add h₂).const_mul (Dg L:ℝ)
  have h₄ := h₃.add ((disk_limit L r).const_mul 2)
  simp only [mul_zero,zero_add,add_zero,pow_one] at h₄
  have hp := zero_lt_one.trans_le (spare_one L)
  have hlt : (Dg L:ℝ)*((spare L)⁻¹*(1/54)) < (1/54)/2^9 := by
    rw [← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,div_lt_iff₀ hp]
    unfold spare reserve
    linarith [show 0 ≤ (Dg L:ℝ) from Nat.cast_nonneg _]
  filter_upwards [h₄.eventually (ge_mem_nhds hlt)] with x hx
  unfold budget fluctBudget
  rw [show 2*latticeBase x*loadFactor (2*fibreLoss L)*(P*x^(1/4:ℝ)/2) =
    c*(latticeBase x*(P*x^(1/4:ℝ))) by unfold c; ring]
  exact hx

def Ready (L : ℕ) (A D P r x : ℝ) :=
  1 < r*x⁻¹ ∧ spare L * loadFactor (2*fibreLoss L)^9 ≤ 2*latticeBase x ∧
  budget L A D P r x ≤ (1/54)/2^9 ∧ (L:ℝ)^5 ≤ latticeBase x

lemma ready_small (L : ℕ) (A D P : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x₀ > (0:ℝ), ∀ x ∈ Set.Ioc 0 x₀, Ready L A D P r x := by
  have ht : Tendsto latticeBase (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/14:ℝ) < 0)
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  filter_upwards [budget_small L A D P r,ht.eventually
    (eventually_ge_atTop (spare L * loadFactor (2*fibreLoss L)^9)),
    ht.eventually (eventually_ge_atTop ((L:ℝ)^5)),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hb hc hw hx hx'
  change 0 < x at hx
  refine ⟨?_,hc.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ (L:ℝ)^5).trans hw) one_le_two),hb,hw⟩
  rw [← div_eq_mul_inv,lt_div_iff₀ hx,one_mul]
  exact hx'

variable {L a : ℕ} [NeZero a] [NeZero L] {A D P r x : ℝ}

theorem step_majorant (ha : 29 ≤ a) (ho : Odd L) (hl : 180 ≤ L) (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hA : 0 < A) (hD : 0 < D) (hP : 0 < P) (hr : Ready L A D P r x)
    {u : Pol (a*L) ℝ} (hs : Supported u) (hu : RootBound (latticeBase x) u (1/54))
    (h₁ : ∀ i, shortSum L u i ≤ D*x^(1/2:ℝ))
    (h₂ : ∀ i, tailSum L u i ≤ A*x^(3/4-ηB)) :
    RootBound (2*latticeBase x)
      (Volume.stepCost a L (fibreLoss L) (P*x^(1/4:ℝ)) (diskRate (r*x⁻¹)) u) ((1/54)/2^9) := by
  have hx' := hx.1
  have hsmall := small_roots (ha.trans (Nat.le_mul_of_pos_right a ho.pos)) ho.pos hx hs hu.nonneg h₁ h₂
  have hf := one_le_mul_of_one_le_of_one_le one_le_two (Volume.fibreLoss_one L)
  have hrate : 0 ≤ diskRate (r*x⁻¹) := by
    have := zero_lt_one.trans hr.1
    unfold diskRate
    positivity
  have h := Volume.step_sum (by omega) ho hl hf
    (by positivity : 0 ≤ P*x^(1/4:ℝ)/2) hrate (spare_one L) hr.2.1
    (discount_support hs) (discount_bound hu) (by norm_num) (small_nn hD hA hx')
    (discount_short hsmall) (by
      change 27 * budget L A D P r x ≤ 1
      linarith only [hr.2.2.1])
  rw [discount_eq] at h
  exact h.replace (by unfold latticeBase; positivity) h.nonneg (fun _ => le_rfl) hr.2.2.1

end
end ConformalQFT.Lattice.Mesh.Quotient
