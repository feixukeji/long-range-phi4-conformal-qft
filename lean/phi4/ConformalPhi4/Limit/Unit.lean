import ConformalPhi4.Limit.UnitSum
import ConformalPhi4.WardDisjointProduct
import ConformalPhi4.BMSOrbitLocal

/-! 从 B3 和实际体活动度的全局界得到任意固定连通锚区的单位界。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Polymer Ins Extraction Cluster Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk}

lemma norm_sum {σ : ℕ} {hσ : 2 ≤ σ} {ι : Type*} {F : ι → BMS.Field σ hσ X → ℂ}
    (h κ : ℝ) (s : Finset ι) (hr : ∀ i ∈ s, Regular (F i)) :
    fieldNorm h κ (fun φ => ∑ i ∈ s, F i φ) ≤ ∑ i ∈ s, fieldNorm h κ (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [fieldNorm]
  | @insert i s hi ih =>
    have hs := fun j hj => hr j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl (ih hs))
    obtain ⟨K,hK⟩ := hr i (mem_insert_self ..)
    obtain ⟨W,hW⟩ := Regular.sum s hs
    change fieldNorm h κ (fun φ => F i φ + (fun ψ => ∑ j ∈ s, F j ψ) φ) ≤ _
    rw [← hK,← hW]
    exact fieldNorm_add_le _ _ K W

lemma h_positive (A : D.Dynamics P ε) : 0 < A.S.rg.h :=
  mul_pos P.cp (Real.rpow_pos_of_pos A.S.pos _)

lemma unit_supported (hc : A.Critical g μ) (n : ℕ) (hb : IsPoly P.L 0 B)
    {φ : BMS.Field A.S.rg.σ A.S.rg.hσ X} (hv : unitMark A g μ n B X φ ≠ 0) :
    IsPoly P.L 0 X ∧ B ⊆ X := by
  obtain ⟨a,ha,hw⟩ := exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  obtain ⟨hf,ht⟩ := mem_filter.mp ha
  have hy (Y) (hY : Y ∈ a) : IsPoly P.L 0 Y := by
    by_contra he
    have he' := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g μ n) (hc.adm n).support Y he
    apply right_ne_zero_of_mul hw
    apply prod_eq_zero hY
    rw [readAt,dif_pos ((mem_fams.mp hf).1 _ hY)]
    exact he' _
  refine ⟨⟨?_,?_⟩,hx ▸ subset_union_left⟩
  · have hu : X = supp id (insert B a) := by rw [← hx,supp,biUnion_insert]; rfl
    rw [hu]
    refine Step.conn_supp ⟨insert_nonempty _ _,fun S hs hn hcl => ?_⟩ fun Y hY => ?_
    · have he : B ∈ S := by
        by_contra he
        obtain ⟨Y,hY⟩ := hn
        rcases mem_insert.mp (hs hY) with rfl|hY'
        · exact he hY
        · exact hcl Y hY B (mem_insert_self ..) he
            (Or.inr fun h => ht Y hY' (apart_symm (fun _ _ => tch_symm) h))
      refine Subset.antisymm hs fun Y hY => ?_
      rcases mem_insert.mp hY with rfl|hY
      · exact he
      · exact by_contra fun h => hcl B he Y (mem_insert_of_mem hY) h (Or.inr (ht _ hY))
    · rcases mem_insert.mp hY with rfl|hY
      · exact hb.1
      · exact (hy Y hY).1
  · rw [← hx]
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact hb.2 x h
    obtain ⟨Y,hY,hx⟩ := mem_U.mp h
    exact (hy Y hY).2 x hx

def freeBlock (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (X : Finset Blk) (x : Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :=
  Complex.exp (-readAt A (potentialAt A g μ n) φ {x})

lemma freeBlock_bound (hc : A.Critical g μ) (he : P.A * ε ≤ 1)
    (n : ℕ) (hx : Layer X) (x : Blk) (h : x ∈ X) :
    Regular (freeBlock A g μ n X x) ∧ ∀ φ, fieldJet A.S.rg.h (freeBlock A g μ n X x) φ ≤ 2 := by
  have hs : ({x} : Finset Blk) ⊆ X := singleton_subset_iff.mpr h
  have hl : Layer {x} := fun z hz => hx _ (hs hz)
  let V := potentialAt A g μ n {x}
  have hr : Regular (fun y => Complex.exp (-V y)) :=
    ((A.trace_bound hl).potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hv := (A.local_est.stability {x} 0 hl (blockRegion {x}) (region_meas _)
    (Set.Subset.refl _) _ _ (hc.couplings he n)).1
  rw [potential_full] at hv
  have heq : freeBlock A g μ n X x = fun φ => Complex.exp (-V (restrictField hs φ)) := by
    funext φ
    rw [freeBlock,readAt,dif_pos hs]
  rw [heq]
  refine ⟨hr.restrict hs,fun φ => (fieldJet_restrict_le hr hs A.S.rg.h φ).trans ?_⟩
  have hq : 0 ≤ quarticOn (blockRegion {x}) (restrictField hs φ) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  refine (stableJet hv (restrictField hs φ)).trans ?_
  have ht := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hq)
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 2^({x} : Finset Blk).card))).trans ?_
  simp

def summand (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (B X : Finset Blk)
    (a : Finset (Finset Blk)) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :=
  (∏ x ∈ B \ U a, freeBlock A g μ n X x φ) * ∏ Y ∈ a, readAt A (A.bulkInput g μ n) φ Y

lemma summand_bound (hc : A.Critical g μ) (he : P.A * ε ≤ 1)
    (n : ℕ) (hx : Layer X) {a} (ha : a ∈ collections P.L B X) :
    Regular (summand A g μ n B X a) ∧
    fieldNorm A.S.rg.h P.κ (summand A g μ n B X a) ≤
      2^B.card * ∏ Y ∈ a, fieldNorm A.S.rg.h P.κ (A.bulkInput g μ n Y) := by
  obtain ⟨ha,hx'⟩ := mem_filter.mp ha
  have hd : (↑a : Set (Finset Blk)).PairwiseDisjoint id := by
    intro Y hY Z hZ h
    exact apart_disjoint (tch_refl P.odd.pos)
      ((mem_fams.mp (mem_filter.mp ha).1).2.2 _ hY _ hZ h)
  have hu : U a ⊆ X := hx' ▸ subset_union_right
  have hb : B ⊆ X := hx' ▸ subset_union_left
  have hf := fun x (h : x ∈ B \ U a) => freeBlock_bound hc he n hx x (hb (mem_sdiff.mp h).1)
  have hp := Regular.prod (B \ U a) (fun x h => (hf x h).1)
  obtain ⟨K,hK⟩ := hc.represents n
  have hr := Regular.prod a (fun Y _ => readSub_regular K Y X)
  have hm := fieldNorm_disjoint K (h_positive A).le P.κp.le a hd hu
  have hv (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
      fieldJet A.S.rg.h (fun ψ => ∏ x ∈ B \ U a, freeBlock A g μ n X x ψ) φ ≤ 2^B.card := by
    refine (fieldJet_prod_le (h_positive A).le _ (fun x h => (hf x h).1) φ).trans ?_
    refine (prod_le_prod' (fun x h => (hf x h).2 φ)).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)
  unfold summand
  rw [← hK]
  refine ⟨hp.mul hr,?_⟩
  simp_rw [mul_comm (∏ x ∈ B \ U a, _)]
  rw [mul_comm (2^B.card : ℝ≥0∞)]
  exact (fieldNorm_mul_bounded hr hp (h_positive A).le P.κ hv).trans
    (mul_le_mul_of_nonneg_right hm zero_le)

def bulkCost (_A : D.Dynamics P ε) :=
  let b := D.center P.L ε
  P.CL * b^(1/2:ℝ) + P.A * b^(3/4-ηB)

theorem unit_bound (hc : A.Critical g μ) (he : P.A * ε ≤ 1) (n : ℕ)
    (hb : IsPoly P.L 0 B) :
    AtMark A 0 B (unitMark A g μ n B) ∧
    large A 0 0 P.κ (unitMark A g μ n B) ≤ ENNReal.ofReal (unitCost P.L B (bulkCost A)) := by
  let K := A.bulkInput g μ n
  let u := fun X => fieldNorm A.S.rg.h P.κ (K X)
  have h₀ (X) (hx : ¬ IsPoly P.L 0 X) : u X = 0 := by
    have h : K X = fun _ => 0 := funext
      (stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g μ n) (hc.adm n).support X hx)
    simp [u,h,fieldNorm]
  have h₁ : polymerNorm P.L 0 0 u ≤ ENNReal.ofReal (bulkCost A) := by
    have hp := A.S.pos
    have hcl := P.Cp
    have hap := P.Ap
    unfold bulkCost
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (hc.input_bounds he n).1
  have h₂ (X) : u X ≠ ⊤ := by
    by_cases hx : IsPoly P.L 0 X
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((le_polymerNorm P.odd.pos le_rfl hx u).trans h₁)
    rw [h₀ X hx]; simp
  let k := fun X => (u X).toReal
  have hβ : 0 ≤ bulkCost A := by
    have := A.S.pos
    have := P.Cp
    have := P.Ap
    unfold bulkCost
    positivity
  have ht := unit_polymer P.odd.pos (B := B) hb.2 (k := k) (fun _ => ENNReal.toReal_nonneg)
    (fun X hx => by simp [k,h₀ X (fun h => hx h.1)]) hβ
    (by simpa only [k,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (h₂ _)] using h₁)
  have hs (X) (h : ¬ IsPoly P.L 0 X) (φ) : unitMark A g μ n B X φ = 0 :=
    by_contra fun h' => h (unit_supported hc n hb h').1
  have eq (X) : unitMark A g μ n B X =
      fun φ => ∑ a ∈ collections P.L B X, summand A g μ n B X a φ := rfl
  refine ⟨⟨hs,fun X h φ => by_contra fun h' => h (unit_supported hc n hb h').2,fun X => ?_⟩,
    (polymerNorm_mono_poly (u := fun X => fieldNorm A.S.rg.h P.κ (unitMark A g μ n B X)) ?_).trans ht⟩
  · by_cases hx : IsPoly P.L 0 X
    · rw [eq]
      exact Regular.sum _ fun _ ha => (summand_bound hc he n hx.2 ha).1
    rw [show unitMark A g μ n B X = fun _ => 0 from funext (hs X hx)]
    exact Regular.const _
  · intro X hx
    rw [eq,ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (by positivity)
      (prod_nonneg fun Y _ => ENNReal.toReal_nonneg))]
    refine (norm_sum _ _ _ (fun _ ha => (summand_bound hc he n hx.2 ha).1)).trans ?_
    refine sum_le_sum fun a ha => (summand_bound hc he n hx.2 ha).2.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    simp only [ENNReal.ofReal_toReal (h₂ _), ENNReal.ofReal_ofNat]
    exact le_rfl

end
end ConformalPhi4.Limit
