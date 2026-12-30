import ConformalPhi4.Limit.Term

/-! B9 的逐项极限。每个乘积至多一个非零的源因子，
噪声调节子在不交聚合物上只收一次。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Reblock Extraction Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε : ℝ} {A : D.Dynamics P ε} {Z : Finset Blk} {j : E3 → ℝ}
  {w : Index A → Data A} {S : Finset (Finset Blk ⊕ Blk)}

lemma major_int (A : D.Dynamics P ε) (hj : Ward1.BC j) {Y} (hy : Layer Y) :
    Integrable (fun ζ => (1+|factor A j ζ|) * major A Y ζ) A.J.M.P := by
  simp only [add_mul,one_mul]
  exact (A.local_est.largeReg_double P.κp.le hy A.alpha_nonneg).add (source_dom A hj hy)

variable (he : P.A*ε ≤ 1) (hw : Controlled A w) (ha : ∀ i X, origin 0 ∉ X → ∀ φ, w i X φ = 0)
    (k : ℕ) (hz : IsPoly P.L 1 Z) (φ : Fld A Z) (hj : Ward1.BC j)

include he hw ha hz hj in
theorem dominated_product (ho : Ok (Tch P.L) S) (hu : occ S ⊆ kids P.L Z) :
    ∃ B ≥ (0:ℝ), ∀ i ζ,
      ‖product S (color A k φ j w i) (noise A k φ i) ζ‖ ≤
        B * ((1+|factor A j ζ|) * major A (kids P.L Z) ζ) := by
  choose b hb h using fun X => (color_facts he hw ha k hz φ hj X).2.2
  have hd : (↑S.toLeft : Set (Finset Blk)).PairwiseDisjoint id :=
    fun X hx Y hy hne => apart_disjoint (tch_refl P.odd.pos) (ho.1 X hx Y hy hne)
  have hb' := prod_nonneg (s := S.toLeft) (fun X _ => hb X)
  refine ⟨(∏ X ∈ S.toLeft, b X) * 4^S.toRight.card,by positivity,fun i ζ => ?_⟩
  have h₁ : ‖∏ X ∈ S.toLeft, color A k φ j w i X ζ‖ ≤
      (∏ X ∈ S.toLeft, b X) * (1+|factor A j ζ|) * major A (kids P.L Z) ζ := by
    rw [norm_prod]
    refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun X _ => h X i ζ)).trans ?_
    rw [prod_mul_distrib,prod_mul_distrib]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (factor_product A j ζ hd) hb')
      (major_product A _ _ hd (subset_union_left.trans hu) ζ)
      (prod_nonneg fun _ _ => (major_pos ..).le) (by positivity)
  have h₂ : ‖∏ l ∈ S.toRight, noise A k φ i l ζ‖ ≤ (4:ℝ)^S.toRight.card := by
    rw [norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ =>
      (noise_facts A he k φ l).2.2 i ζ)).trans_eq (prod_const _)
  rw [product,norm_mul]
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq (by ring)

include he hw ha hz hj in
theorem integrated_limit (ho : Ok (Tch P.L) S) :
    Converges A fun i => ∫ ζ, product S (color A k φ j w i) (noise A k φ i) ζ ∂A.J.M.P := by
  by_cases hu : occ S ⊆ kids P.L Z
  swap
  · refine (Converges.const 0).congr fun i => Eq.symm (integral_eq_zero_of_ae
      (Eventually.of_forall fun ζ => outside_product A _ _ _ hz φ hu _ ?_ ζ))
    intro X hx ζ
    rw [color,colored,pulled_out A hz _ _ X hx,pulled_out A hz _ _ X hx,mul_zero,add_zero]
  obtain ⟨B,_,hB⟩ := dominated_product he hw ha k hz φ hj ho hu
  refine Converges.integral ?_ ?_ ((major_int A hj (kids_level P.odd (i := 0) hz.2)).const_mul B) hB
  · intro ζ
    unfold product
    exact (Converges.prod _ fun X _ => (color_facts he hw ha k hz φ hj X).1 ζ).mul
      (Converges.prod _ fun x _ => (noise_facts A he k φ x).1 ζ)
  · intro i
    exact ((Finset.measurable_prod _ (fun X _ => (color_facts he hw ha k hz φ hj X).2.1 i)).mul
      (Finset.measurable_prod _ (fun x _ => (noise_facts A he k φ x).2.1 i))).aestronglyMeasurable

abbrev fine (A : D.Dynamics P ε) (k : ℕ) (φ : Fld A Z) (i : Index A) :=
  fineWeight P.odd ε A.J.D.cov (state A k i).g (state A k i).m φ

lemma fine_limit (l : Blk) : Converges A fun i => fine A k φ i l := by
  unfold fine fineWeight
  split
  · exact (potential_limit (g_limit A k) (m_limit A k) _ _).neg.cexp
  · exact Converges.const _

include he hw ha hz hj in
theorem fluct_limit (Y : Finset Blk) :
    Converges A fun i => fluctStep P.L A.J.M.P (kids P.L (nb Z)) (fine A k φ i)
      (color A k φ j w i) (noise A k φ i) Y := by
  unfold fluctStep 𝒮 Extraction.act
  refine Converges.sum _ fun S _ => ?_
  by_cases ho : Ok (Tch P.L) S
  · simp only [wgt,if_pos ho,Pi.mul_apply,Finset.prod_apply]
    exact (integrated_limit he hw ha k hz φ hj ho).mul
      (Converges.prod _ fun x _ => fine_limit k φ x)
  · simp only [wgt,if_neg ho]; exact Converges.const _

end
end ConformalPhi4.Limit
