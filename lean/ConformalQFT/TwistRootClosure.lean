import ConformalQFT.TwistRootBudget

/-! Close the changing weight and then return to the two original
norms. For the zero-field norm the tail is paid for by the same
large-support estimate because the smaller radius is admissible. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Pol Activities Supported RootBound latticeBase)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {a L : ℕ} [NeZero a] {κ h t x D G : ℝ} {U : Activities a}

lemma change_weight {s : Stage} (hr : s.Range G) {w : Pol a ℝ}
    (hw : RootBound (2*latticeBase s.x) w ((1/54)/2^9))
    (hu : ∀ X, JetBd s.h κ X (U X) (w X)) :
    (∀ X, JetBd s.next.h κ X (U X) (jetCost s.next.h κ U X) ∧
      hCost s.next.h κ X (U X) ≠ ⊤) ∧
    RootBound (latticeBase s.next.x) (jetCost s.next.h κ U) (1/54) := by
  have hj (X) := (hu X).enlarge (next_radius hr)
  have hx := hr.2.2.2.2.2.2.2.1
  have hb : 0 ≤ latticeBase s.next.x := Real.rpow_nonneg (mul_nonneg hx.le hr.rpos.le) _
  have hv := hw.weaken hb (next_base hr)
  refine ⟨fun X => ⟨(hj X).sharpen,ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hj X).cost⟩,
    fun _ => ENNReal.toReal_nonneg,fun i => ?_⟩
  have hl : ∀ X, jetCost s.next.h κ U X ≤ 2^9*w X := fun X =>
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj X).cost).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hw.nonneg _)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hv.bound i)
    (by norm_num : (0:ℝ) ≤ 2^9)).trans_eq (by norm_num))
  unfold Volume.rootSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [mul_left_comm (2^9:ℝ)]
  exact mul_le_mul_of_nonneg_left (hl X) (pow_nonneg hb _)

lemma empty_roots (a : ℕ) [NeZero a] (h κ x : ℝ) :
    (∀ X, JetBd h κ X ((0 : Activities a) X) (jetCost h κ 0 X) ∧
      hCost h κ X ((0 : Activities a) X) ≠ ⊤) ∧
    RootBound (latticeBase x) (jetCost h κ (0 : Activities a)) (1/54) := by
  refine ⟨fun X => ⟨(JetBd.zero h κ X).sharpen,by simp [cost_zero]⟩,
    fun _ => ENNReal.toReal_nonneg,fun i => ?_⟩
  norm_num [Volume.rootSum,jetCost,cost_zero]

lemma finish_roots (ha : 29 ≤ a) (hx : x ∈ Ioc (0:ℝ) 1) (ht : t ≤ h)
    (hle : (L:ℝ)^5 ≤ latticeBase x) (hm : Volume.Local U) (hs : Supported U)
    (hj : ∀ X, JetBd h κ X (U X) (jetCost h κ U X) ∧ hCost h κ X (U X) ≠ ⊤)
    (hb : RootBound (latticeBase x) (jetCost h κ U) (1/54))
    (h₁ : ∀ i, shortSum L (jetCost h κ U) i ≤ D*x^(1/2:ℝ))
    (h₂ : ∀ i, shortSum L (starCost t U) i ≤ D*x^2) :
    Roots L h t κ U ((D+((L:ℝ)^5)^28)*x^(1/2:ℝ)) ((D+((L:ℝ)^5)^28)*x^2) := by
  have hB : 0 ≤ (L:ℝ)^5 := by positivity
  have hf X := ne_top_of_le_ne_top (hj X).2 (zeroCost_le ht X (U X) κ)
  have he (X) : starCost t U X ≤ jetCost h κ U X :=
    ENNReal.toReal_mono (hj X).2 (zeroCost_le ht X (U X) κ)
  have hq : x^2 ≤ x^(1/2:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num)
  have hsup := jet_supported hs h κ
  have hsup' := star_supported hs t
  refine ⟨hm,hs,jetCost h κ U,starCost t U,hsup,hsup',?_,?_,fun X => (hj X).1,?_⟩
  · have hv := Volume.combine_roots ha hx.1 hB hle hb hb.nonneg hsup (fun _ => le_rfl) h₁
    rw [add_mul]
    exact hv.replace hB hb.nonneg (fun _ => le_rfl)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (pow_nonneg hB _)))
  · rw [add_mul]
    exact Volume.combine_roots ha hx.1 hB hle hb (fun _ => ENNReal.toReal_nonneg) hsup' he h₂
  intro X f hF
  exact (ENNReal.ofReal_le_iff_le_toReal (hf X)).mp
    (le_iSup_of_le f (le_iSup_of_le hF le_rfl))

end
end ConformalQFT.Lattice.Mesh.Quotient
