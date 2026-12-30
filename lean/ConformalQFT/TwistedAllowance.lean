import ConformalQFT.TwistedExtract

/-! The numerical estimates for the marked step at the fixed weight
`L⁵`. The allowance is chosen before the reference coupling. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Slice RootBound rootSum shortPart fluctCost
  fluctBudget smallCost loadFactor)
open Cluster Polymer Extraction Reblock Ins ActBound
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss
local instance (priority := high) allowanceEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {θ h κ b c d δ : ℝ} {u w : Pol a ℝ}
    {U W : Activities a}

lemma multiply_root (hw : RootBound b w c) (hd : 0 ≤ d) :
    RootBound b (fun X => d*w X) (d*c) := by
  refine ⟨fun X => mul_nonneg hd (hw.nonneg X),fun x => ?_⟩
  simpa only [rootSum,mul_sum,mul_left_comm d] using mul_le_mul_of_nonneg_left (hw.bound x) hd

lemma multiply_mass (hw : RootBound ((L:ℝ)^5) w 1) (hd : 0 ≤ d)
    {i : Volume.Site a} (hi : At i W) (hj : ∀ X, JetBd h κ X (W X) (d*w X)) :
    JetMass L (2*h) κ W (2^9*d) := by
  have he := multiply_root (multiply_root hw hd) (show (0:ℝ) ≤ 2^9 by positivity)
  rw [mul_one] at he
  exact anchored hi he (fun X => (hj X).enlarge le_rfl)

lemma rooted_mass (hb : JetMass L h κ W b) :
    RootBound ((L:ℝ)^5) (jetCost h κ W) b ∧
    ∀ X, JetBd h κ X (W X) (jetCost h κ W X) := by
  obtain ⟨w,hw,he,hj⟩ := hb
  have ht (X) : JetBd h κ X (W X) (w X) := hj X
  refine ⟨⟨fun X => ENNReal.toReal_nonneg,fun x => ?_⟩,fun X => (ht X).sharpen⟩
  unfold rootSum
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
    (f := fun Y : Finset (Volume.Site a) => ((L:ℝ)^5)^Y.card * w Y)
    (subset_univ (univ.powerset.filter (fun X : Finset (Volume.Site a) => x ∈ X)))
    (fun Y _ _ => mul_nonneg (by positivity) (hw Y))).trans he)
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht X).cost).trans_eq
      (ENNReal.toReal_ofReal (hw X))) (by positivity)

lemma allowance (L : ℕ) :
    ∃ θ ∈ Set.Ioc (0:ℝ) 1, 27 * (fluctBudget L ((L:ℝ)^5) 12 θ (2*θ) (2*θ) 1 +
      2 * smallCost L ((L:ℝ)^5) θ) ≤ 1 := by
  let f := fun θ => 27 * (fluctBudget L ((L:ℝ)^5) 12 θ (2*θ) (2*θ) 1 +
    2 * smallCost L ((L:ℝ)^5) θ)
  have hc : Continuous f := by unfold f fluctBudget smallCost; fun_prop
  have h₀ : f 0 < 1 := by simp [f,fluctBudget,smallCost]
  have h : ∀ᶠ θ in 𝓝[>] (0:ℝ), f θ ≤ 1 := (hc.continuousWithinAt.tendsto).eventually
    (ge_mem_nhds h₀)
  exact ((show ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and h).exists

lemma weight_room (hL : 65536 ≤ L) : 1 * loadFactor 12 ^ 9 ≤ (L:ℝ)^5 := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have ht : loadFactor 12 ≤ 216 := by
    unfold loadFactor
    nlinarith [Real.exp_pos 1]
  rw [one_mul]
  refine (pow_le_pow_left₀ (zero_le_one.trans (Volume.load_one (by norm_num))) ht 9).trans ?_
  exact (by norm_num : (216:ℝ)^9 ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL) _)

lemma sum_cost [NeZero L] (ha : 29 ≤ a) (ho : Odd L) (hL : 65536 ≤ L)
    (ht : 0 < θ)
    (hb : 27 * (fluctBudget L ((L:ℝ)^5) 12 θ (2*θ) (2*θ) 1 +
      2 * smallCost L ((L:ℝ)^5) θ) ≤ 1)
    {w : Pol (a*L) ℝ} (hs : Supported w) (hw : RootBound ((L:ℝ)^5) w (2*θ)) :
    RootBound ((L:ℝ)^5) (totalCost (fluctCost a L 12 θ w) θ) 1 := by
  have hshort : RootBound ((L:ℝ)^5) (shortPart w) (2*θ) := by
    refine hw.replace (by positivity) (fun X => ?_) (fun X => ?_) le_rfl
    · unfold shortPart
      split <;> first | exact hw.nonneg _ | exact le_rfl
    unfold shortPart
    split <;> first | exact le_rfl | exact hw.nonneg _
  have hl : 180 ≤ L := by omega
  have hc : 1 ≤ (12:ℝ) := by norm_num
  have hθ : 0 ≤ 2*θ := by positivity
  have hz := Volume.smallCost_nonneg L ((L:ℝ)^5) ht.le
  have he := Volume.step_sum (show 9 ≤ a by omega) ho hl hc ht.le ht.le le_rfl
    (weight_room hL) hs hw hθ hθ hshort hb
  have hf := Volume.fluctuation_sum ho hl hc ht.le le_rfl
    (weight_room hL) hs hw hθ hθ hshort (by linarith only [hb,hz])
  have hi := hf.weaken (by positivity : 0 ≤ ((L:ℝ)^5)*2)
    (le_mul_of_one_le_right (by positivity) Volume.one_exp)
  have h := he.add (multiply_root (hi.factor zero_le_two) zero_le_two)
  exact ⟨h.nonneg,fun x => (h.bound x).trans (by linarith only [hb,hz])⟩

lemma share (hδ : 0 < δ) (hθ : 0 < θ) (hb : 0 < b)
    (hu : Supported u) (hr : RootBound ((L:ℝ)^5) u (δ*θ))
    (hj : ∀ X, JetBd h κ X (U X) (u X))
    (hs : Supported W) (hw : JetMass L h (2*κ) W b) :
    let Z := ((θ/b:ℝ):ℂ) • W
    ∃ w : Pol a ℝ, Supported w ∧ RootBound ((L:ℝ)^5) w (2*θ) ∧
      (∀ X, JetBd h κ X (U X) (δ*w X)) ∧ ∀ X, JetBd h (2*κ) X (Z X) (w X) := by
  intro Z
  let v := jetCost h (2*κ) W
  obtain ⟨h₁,h₂⟩ := rooted_mass hw
  have hv := jet_supported hs h (2*κ)
  have ht := (multiply_root hr (inv_nonneg.mpr hδ.le)).add
    (multiply_root h₁ (div_nonneg hθ.le hb.le))
  rw [inv_mul_cancel_left₀ hδ.ne',div_mul_cancel₀ _ hb.ne',← two_mul] at ht
  refine ⟨(fun X => δ⁻¹ * u X) + (fun X => θ/b * v X),?_,ht,?_,?_⟩
  · intro X hx
    simp only [Pi.add_apply,v,hu X hx,hv X hx,mul_zero,add_zero]
  · intro X
    refine (hj X).mono ?_
    rw [Pi.add_apply,mul_add,mul_inv_cancel_left₀ hδ.ne']
    exact le_add_of_nonneg_right (mul_nonneg hδ.le
      (mul_nonneg (div_nonneg hθ.le hb.le) (h₁.nonneg X)))
  intro X
  refine ((h₂ X).smul ((θ/b:ℝ):ℂ)).mono ?_
  rw [Pi.add_apply,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hr.nonneg X))

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
