import ConformalQFT.TwistEndPotential

/-! Bounds on the finite gas. All polymers of a family together use at
most one full-box regulator. Removing the empty family gains one activity
factor. The estimate with a hole also holds for an empty hole. -/
namespace ConformalQFT.Lattice.Mesh.End
open MeasureTheory Set ConformalPhi4 Flow Flow.FC Tiling BMS Classical
open Polymer Extraction Ins Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local instance (priority := high) terminalEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {q H : ℕ} [NeZero q] {g m c A κ δ b : ℝ} {U W : Volume.Activities q} {φ : Sm}

def guardExp (κ : ℝ) (q : ℕ) [NeZero q] (φ : Sm) := Real.exp (κ * radius q φ ^ 2)

def families (q : ℕ) [NeZero q] := fams Volume.Adj (univ : Finset (Volume.Site q))

lemma empty_mem (q : ℕ) [NeZero q] : ∅ ∈ families q :=
  mem_fams.mpr ⟨by simp,by simp [Fam]⟩

def coverCost (q : ℕ) (A : ℝ) [NeZero q] := Real.exp (cost A) ^ Fintype.card (Volume.Site q)

def gasCost (q : ℕ) (A : ℝ) [NeZero q] :=
  ((families q).card:ℝ) * coverCost q A

lemma gasCost_pos (q : ℕ) (A : ℝ) [NeZero q] : 0 < gasCost q A := by
  have h : 0 < (families q).card := card_pos.mpr ⟨_,empty_mem q⟩
  unfold gasCost coverCost
  positivity

omit [NeZero q] in
lemma product_bound {S : Finset (Finset (Volume.Site q))}
    (h : Fam Volume.Adj S) (hu : size κ δ U) (hφ : twistedField q φ) :
    ‖∏ Y ∈ S, evalA U φ Y‖ ≤ δ^S.card * Volume.reg κ (Polymer.U S) φ := by
  rw [norm_prod,Volume.reg_U h.2,← prod_const,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun Y _ => hu.2 Y φ hφ

lemma uncovered (hH : Odd H) (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : |m| ≤ g) (hc : |c| ≤ A) (φ : Sm) (Y : Finset (Volume.Site q)) :
    ‖∏ i ∈ Y, weight H g m c φ i‖ ≤ coverCost q A := by
  rw [norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => weight_bound hH hA hg hg' hm hc φ i)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (Real.one_le_exp (cost_nn hA)) (card_le_univ Y)

lemma sum_bound (hH : Odd H) (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : |m| ≤ g) (hc : |c| ≤ A) (hk : 0 < κ) (hu : size κ δ U)
    (hφ : twistedField q φ) {T : Finset (Finset (Finset (Volume.Site q)))}
    (ht : T ⊆ families q) (Y : Finset (Finset (Volume.Site q)) → Finset (Volume.Site q))
    {p : ℝ} (hp : 0 ≤ p) (hpow : ∀ S ∈ T, δ^S.card ≤ p) :
    ‖∑ S ∈ T, (∏ i ∈ Y S, weight H g m c φ i) * ∏ X ∈ S, evalA U φ X‖ ≤
      gasCost q A * p * guardExp κ q φ := by
  have hv : 0 ≤ coverCost q A := by unfold coverCost; positivity
  have hr : 0 ≤ guardExp κ q φ := (Real.exp_pos _).le
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _S ∈ T, coverCost q A * (p * guardExp κ q φ) := by
      refine sum_le_sum fun S hS => ?_
      rw [norm_mul]
      have h := product_bound (mem_fams.mp (ht hS)).2 hu hφ
      exact mul_le_mul (uncovered hH hA hg hg' hm hc φ _) (h.trans
        (mul_le_mul (hpow S hS) (reg_le hk.le _ _) (Volume.reg_pos ..).le hp)) (norm_nonneg _) hv
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,gasCost,← mul_assoc,← mul_assoc]
      gcongr

lemma read_meas (hH : Odd H) (g m c : ℝ) (hu : size κ δ U) :
    Measurable (read H g m c U) := by
  unfold read Volume.Z gasOn
  exact Finset.measurable_sum _ fun _ _ =>
    (Finset.measurable_prod _ fun i _ => weight_meas hH g m c i).mul
      (Finset.measurable_prod _ fun Y _ => hu.1 Y)

lemma insertion_meas (hH : Odd H) (g m c : ℝ) (hu : size κ δ U) (hw : size κ b W) :
    Measurable (insertion H g m c U W) := by
  unfold insertion Volume.Marked insertOne gOut
  exact Finset.measurable_sum _ fun Y _ => (hw.1 Y).mul
    (Finset.measurable_sum _ fun _ _ =>
      (Finset.measurable_prod _ fun i _ => weight_meas hH g m c i).mul
        (Finset.measurable_prod _ fun X _ => hu.1 X))

lemma read_le (hH : Odd H) (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : |m| ≤ g) (hc : |c| ≤ A) (hk : 0 < κ) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hu : size κ δ U) (hφ : twistedField q φ) :
    ‖read H g m c U φ‖ ≤ gasCost q A * guardExp κ q φ := by
  simpa only [mul_one] using! sum_bound hH hA hg hg' hm hc hk hu hφ
    (Subset.refl (families q)) (fun S => univ \ Polymer.U S) zero_le_one
    (fun _ _ => pow_le_one₀ hd.1.le hd.2)

lemma read_error (hH : Odd H) (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : |m| ≤ g) (hc : |c| ≤ A) (hk : 0 < κ) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hu : size κ δ U) (hφ : twistedField q φ) :
    ‖read H g m c U φ - ∏ i : Volume.Site q, weight H g m c φ i‖ ≤
      gasCost q A * δ * guardExp κ q φ := by
  let f (S : Finset (Finset (Volume.Site q))) :=
    (∏ i ∈ univ \ Polymer.U S, weight H g m c φ i) * ∏ Y ∈ S, evalA U φ Y
  have he : f ∅ = ∏ i : Volume.Site q, weight H g m c φ i := by simp [f,Polymer.U]
  change ‖(∑ S ∈ families q, f S) - _‖ ≤ _
  rw [← he,← sum_erase_eq_sub (empty_mem q)]
  exact sum_bound hH hA hg hg' hm hc hk hu hφ (erase_subset ∅ (families q))
    (fun S => univ \ Polymer.U S) hd.1.le fun S hS =>
      pow_le_of_le_one hd.1.le hd.2 (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1))

def markCost (q : ℕ) (A : ℝ) [NeZero q] :=
  (((univ : Finset (Volume.Site q)).powerset.card:ℝ) + 1) * gasCost q A

lemma markCost_pos (q : ℕ) (A : ℝ) [NeZero q] : 0 < markCost q A :=
  mul_pos (by positivity) (gasCost_pos q A)

lemma insertion_le (hH : Odd H) (hA : 1 ≤ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : |m| ≤ g) (hc : |c| ≤ A) (hk : 0 < κ) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hu : size κ δ U) (hb : 0 ≤ b) (hw : size κ b W) (hφ : twistedField q φ) :
    ‖insertion H g m c U W φ‖ ≤ markCost q A * b * guardExp κ q φ ^ 2 := by
  let Λ := (univ : Finset (Volume.Site q))
  let v := weight (q := q) H g m c φ
  have hh (X : Finset (Volume.Site q)) :
      ‖gOut Volume.Adj Λ v (evalA U φ) X‖ ≤ gasCost q A * guardExp κ q φ := by
    have h := sum_bound hH hA hg hg' hm hc hk hu hφ
      (filter_subset (fun S => ∀ Y ∈ S, Apart Volume.Adj X Y) (families q))
      (fun S => Λ \ (X ∪ Polymer.U S)) zero_le_one (fun _ _ => pow_le_one₀ hd.1.le hd.2)
    rw [mul_one] at h
    refine le_trans (le_of_eq ?_) h
    unfold gOut
    congr 2
    all_goals congr!
  have hr : 0 ≤ guardExp κ q φ := (Real.exp_pos _).le
  have hG := gasCost_pos q A
  unfold insertion Volume.Marked insertOne
  refine (norm_sum_le ..).trans (le_trans (b :=
    ∑ _X ∈ Λ.powerset, b * guardExp κ q φ * (gasCost q A * guardExp κ q φ))
    (sum_le_sum fun X _ => ?_) ?_)
  · rw [norm_mul]
    exact mul_le_mul ((hw.2 X φ hφ).trans (mul_le_mul_of_nonneg_left (reg_le hk.le X φ) hb))
      (hh X) (norm_nonneg _) (mul_nonneg hb hr)
  rw [sum_const,nsmul_eq_mul,markCost]
  change (Λ.powerset.card:ℝ) * (b * guardExp κ q φ * (gasCost q A * guardExp κ q φ)) ≤ _
  refine le_trans (b := (Λ.powerset.card:ℝ) * gasCost q A * b * guardExp κ q φ^2)
    (le_of_eq (by ring)) ?_
  unfold Λ
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end
end ConformalQFT.Lattice.Mesh.End
