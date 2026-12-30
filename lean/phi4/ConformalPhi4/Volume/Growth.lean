import ConformalPhi4.Volume.ScaleReg
import ConformalPhi4.Volume.LocalStep
import ConformalPhi4.Volume.Moment

/-! Scalar bounds for the admissibility argument. These constants may depend
on the volume. All four corners have the same Gaussian majorant. -/
open MeasureTheory Finset ProbabilityTheory Filter
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS BMS.FluctuationLaw Cluster Polymer Classical

local instance (priority := high) growthEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} {Y X : Finset (Site a)} {κ : ℝ}

def Growth (κ : ℝ) (X : Finset (Site a)) (f : Sm → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ periodicSet a, ‖f φ‖ ≤ C * reg κ X φ

def Controlled (κ : ℝ) (K : Activities a) := Local K ∧ ∀ X, Growth κ X (K X)

lemma Growth.zero (κ : ℝ) (X : Finset (Site a)) : Growth κ X 0 :=
  ⟨0,le_rfl,by simp⟩

lemma Growth.add {f g : Sm → ℂ} (hf : Growth κ X f) (hg : Growth κ X g) :
    Growth κ X (f+g) := by
  obtain ⟨b,hb,h⟩ := hf
  obtain ⟨c,hc,h'⟩ := hg
  exact ⟨b+c,add_nonneg hb hc,fun φ hp => (norm_add_le _ _).trans
    (by rw [add_mul]; exact add_le_add (h φ hp) (h' φ hp))⟩

lemma Growth.neg {f : Sm → ℂ} (hf : Growth κ X f) : Growth κ X (-f) := by
  obtain ⟨b,hb,h⟩ := hf
  exact ⟨b,hb,fun φ hp => by rw [Pi.neg_apply,norm_neg]; exact h φ hp⟩

lemma Growth.sub {f g : Sm → ℂ} (hf : Growth κ X f) (hg : Growth κ X g) :
    Growth κ X (f-g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Growth.sum {ι : Type*} (S : Finset ι) {f : ι → Sm → ℂ} (h : ∀ i ∈ S, Growth κ X (f i)) :
    Growth κ X (fun φ => ∑ i ∈ S, f i φ) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Growth.zero _ _
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Growth.const_mul {f : Sm → ℂ} (hf : Growth κ X f) (c : ℂ) :
    Growth κ X (fun φ => c * f φ) := by
  obtain ⟨b,hb,h⟩ := hf
  refine ⟨‖c‖*b,by positivity,fun φ hp => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h φ hp) (norm_nonneg _)

lemma Growth.mono {f : Sm → ℂ} {τ : ℝ} (h : Growth κ X f) (hk : κ ≤ τ) :
    Growth τ X f := by
  obtain ⟨b,hb,hf⟩ := h
  exact ⟨b,hb,fun φ hp => (hf φ hp).trans (mul_le_mul_of_nonneg_left (prod_le_prod
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ => G_le hk _ _)) hb)⟩

lemma Controlled.add {K J : Activities a} (hk : Controlled κ K) (hj : Controlled κ J) :
    Controlled κ (K+J) :=
  ⟨fun X => Subring.add_mem _ (hk.1 X) (hj.1 X),fun X => (hk.2 X).add (hj.2 X)⟩

lemma Controlled.mono {K : Activities a} (hk : Controlled κ K) {τ : ℝ} (he : κ ≤ τ) :
    Controlled τ K := ⟨hk.1,fun X => (hk.2 X).mono he⟩

lemma disjoint_of_pw {S : Finset (Finset (Site a))} (hp : PW (Apart Adj) id S) :
    (S : Set (Finset (Site a))).PairwiseDisjoint id := by
  intro X hx Y hy hn
  exact disjoint_left.mpr fun i hi hi' => hp _ hx _ hy hn i hi i hi' (adj_refl _)

lemma reg_U {S : Finset (Finset (Site a))} (hd : PW (Apart Adj) id S) (κ : ℝ) (φ : Sm) :
    reg κ (U S) φ = ∏ Y ∈ S, reg κ Y φ := by
  unfold reg U
  convert prod_biUnion (f := siteG κ φ) (disjoint_of_pw hd) using 1
  all_goals congr!

lemma Growth.prod (S : Finset (Finset (Site a))) (hd : PW (Apart Adj) id S)
    {f : Activities a} (h : ∀ X ∈ S, Growth κ X (f X)) :
    Growth κ (U S) (fun φ => ∏ X ∈ S, f X φ) := by
  have H (X) : ∃ b : ℝ, 0 ≤ b ∧ (X ∈ S → ∀ φ ∈ periodicSet a, ‖f X φ‖ ≤ b * reg κ X φ) := by
    by_cases hx : X ∈ S
    · obtain ⟨b,hb,he⟩ := h X hx; exact ⟨b,hb,fun _ => he⟩
    exact ⟨0,le_rfl,fun hh => (hx hh).elim⟩
  choose b hb he using H
  refine ⟨∏ X ∈ S, b X,prod_nonneg fun _ _ => hb _,fun φ hp => ?_⟩
  rw [norm_prod,reg_U hd,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun X hx => he X hx φ hp)

lemma Growth.mul {f g : Sm → ℂ} (hf : Growth κ X f) (hg : Growth κ Y g) (hd : Disjoint X Y) :
    Growth κ (X ∪ Y) (fun φ => f φ * g φ) := by
  obtain ⟨b,hb,h⟩ := hf
  obtain ⟨c,hc,h'⟩ := hg
  refine ⟨b*c,by positivity,fun φ hp => ?_⟩
  rw [norm_mul,reg,prod_union hd,mul_mul_mul_comm]
  exact mul_le_mul (h φ hp) (h' φ hp) (norm_nonneg _) (mul_nonneg hb (reg_pos ..).le)

theorem value_fieldNorm {σ : ℕ} {hσ : 2 ≤ σ} {Y : Finset Blk} {h b : ℝ}
    {f : BMS.Field σ hσ Y → ℂ} (hb : 0 ≤ b) (hf : fieldNorm h κ f ≤ ENNReal.ofReal b)
    (ψ : BMS.Field σ hσ Y) : ‖f ψ‖ ≤ b * largeReg κ ψ := by
  have hj := (fieldJet_le_fieldNorm_mul h κ f ψ).trans (mul_le_mul_of_nonneg_right hf zero_le)
  rw [← ENNReal.ofReal_mul hb] at hj
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (Real.exp_pos _).le)).mp
  refine le_trans ?_ hj
  unfold fieldJet activityJet
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_range.mpr (by decide : 0 < 10)))
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul]
  exact sharp_eval_le _ Fin.elim0 (fun i => Fin.elim0 i)

end
end ConformalPhi4.Volume
