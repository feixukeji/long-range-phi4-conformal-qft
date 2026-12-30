import ConformalQFT.TwistBringProduct

/-! On a compatible family exactly one polymer can contain the anchor.
Only its cost is exempt from the small factor. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Cluster Polymer Extraction Reblock
open Volume (Activities Pol Adj At Local atCost)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
attribute [local instance high] bringEq

variable {n : ℕ} {h κ δ ρ p : ℝ} {i : Volume.Site n}
    {V W : Activities n} {w : Pol n ℝ} {j : Sm → ℂ} {D : Family n}

def selectAt (i : Volume.Site n) (V W : Activities n) : Activities n :=
  fun Y => if i ∈ Y then W Y else V Y

def hitWeight (i : Volume.Site n) (j : Sm → ℂ) (D : Family n) : Sm → ℂ :=
  if i ∈ Polymer.U D.toLeft then j else 0

def anchorFee (i : Volume.Site n) (δ : ℝ) (w : Pol n ℝ) : Pol n ℝ :=
  fun Y => atCost i δ⁻¹ Y * (δ*w Y)

lemma select_local (i : Volume.Site n) (hv : Local V) (hw : Local W) :
    Local (selectAt i V W) := by
  intro Y
  rw [selectAt]
  split
  · exact hw Y
  exact hv Y

lemma hit_meas (i : Volume.Site n) (hj : Measurable j) (D : Family n) :
    Measurable (hitWeight i j D) := by
  unfold hitWeight
  split
  · exact hj
  exact measurable_const

lemma hit_le (i : Volume.Site n) {r : Sm → ℝ} (hj : ∀ ζ, ‖j ζ‖ ≤ ρ*r ζ) (D : Family n)
    (ζ : Sm) : ‖hitWeight i j D ζ‖ ≤ ρ*r ζ := by
  unfold hitWeight
  split
  · exact hj ζ
  simpa only [Pi.zero_apply,norm_zero] using (norm_nonneg _).trans (hj ζ)

lemma anchorFee_nn (i : Volume.Site n) (hδ : 0 < δ) (hw : ∀ Y, 0 ≤ w Y) (Y) :
    0 ≤ anchorFee i δ w Y := by
  refine mul_nonneg ?_ (mul_nonneg hδ.le (hw Y))
  unfold atCost
  split <;> positivity

lemma double_strength (hk : 0 < κ) (hδ : 0 < δ) (hw : ∀ Y, 0 ≤ w Y)
    (hv : ∀ Y, JetBd h κ Y (V Y) (δ*w Y)) (Y) : JetBd h (2*κ) Y (V Y) (δ*w Y) := by
  intro φ hp f hf
  obtain ⟨hd,hb⟩ := hv Y φ hp f hf
  exact ⟨hd,hb.trans (mul_le_mul_of_nonneg_left (reg_enlarge (by linarith : κ ≤ 2*κ) Y φ)
    (mul_nonneg hδ.le (hw Y)))⟩

lemma select_jet (i : Volume.Site n) (hδ : 0 < δ)
    (hv : ∀ Y, JetBd h (2*κ) Y (V Y) (δ*w Y))
    (hw : ∀ Y, JetBd h (2*κ) Y (W Y) (w Y)) (Y) :
    JetBd h (2*κ) Y (selectAt i V W Y) (anchorFee i δ w Y) := by
  by_cases hi : i ∈ Y
  · rw [selectAt,anchorFee,atCost,if_pos hi,if_pos hi,inv_mul_cancel_left₀ hδ.ne']
    exact hw Y
  rw [selectAt,anchorFee,atCost,if_neg hi,if_neg hi,one_mul]
  exact hv Y

lemma ordinary_cost (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hp : 0 ≤ p) (hw : ∀ Y, 0 ≤ w Y)
    (hd : D.Nonempty) :
    (∏ Y ∈ D.toLeft, δ*w Y) * (δ*p)^D.toRight.card * 1 ≤
      (∏ Y ∈ D.toLeft, w Y) * p^D.toRight.card * δ := by
  rw [prod_mul_distrib,prod_const,mul_pow,mul_one,mul_mul_mul_comm,← pow_add,
    card_toLeft_add_card_toRight,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hδ.1.le hδ.2 (card_pos.mpr hd).ne')
    (mul_nonneg (prod_nonneg fun Y _ => hw Y) (pow_nonneg hp _))

lemma response_cost (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hρ : 0 ≤ ρ) (hp : 0 ≤ p)
    (hw : ∀ Y, 0 ≤ w Y) (i : Volume.Site n) (ho : Ok Adj D) (hd : D.Nonempty) :
    (∏ Y ∈ D.toLeft, anchorFee i δ w Y) * (δ*p)^D.toRight.card * ρ ≤
      (∏ Y ∈ D.toLeft, w Y) * p^D.toRight.card * (δ^(D.card-1)*ρ) := by
  have h₁ : atCost i δ⁻¹ (U D.toLeft) ≤ δ⁻¹ := by
    unfold atCost
    split
    · exact le_rfl
    exact one_le_inv₀ hδ.1 |>.mpr hδ.2
  have h₂ : atCost i δ⁻¹ (U D.toLeft) * δ^D.card ≤ δ^(D.card-1) := by
    refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hδ.1.le _)).trans_eq ?_
    rw [← div_eq_inv_mul,div_eq_iff hδ.1.ne',← pow_succ,Nat.sub_add_cancel (card_pos.mpr hd)]
  unfold anchorFee
  rw [prod_mul_distrib,Volume.atCost_prod i δ⁻¹ ho.1,prod_mul_distrib,prod_const,mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hρ)
    (mul_nonneg (prod_nonneg fun Y _ => hw Y) (pow_nonneg hp _)))
  rw [← card_toLeft_add_card_toRight (u := D),pow_add]
  ring

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
