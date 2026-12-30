import ConformalPhi4.Limit.SourceDom

/-! 带源的一个相容族。把唯一锚聚合物的乘子提出为公共噪声权重。
相容积及其带权版本都可积。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Reblock Ins Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {Z : Finset Blk} {j : E3 → ℝ}
  {S : Finset (Finset Blk ⊕ Blk)}

def product (S : Finset (Finset Blk ⊕ Blk)) (K : Finset Blk → Sm → ℂ) (p : Blk → Sm → ℂ)
    (ζ : Sm) := (∏ X ∈ S.toLeft, K X ζ) * ∏ l ∈ S.toRight, p l ζ

def pulled (A : D.Dynamics P ε) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z)
    (w : Data A) (X : Finset Blk) (ζ : Sm) : ℂ :=
  if hx : ∀ x ∈ X, up (L := P.L) x ∈ Z then
    w X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ + shrinkField P.odd (scalingDimension ε) hx φ) else 0

def noiseP (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z) :=
  fineDifference P.odd ε A.J.D.cov (A.input g μ n).g (A.input g μ n).m φ

lemma outside_product (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ)
    (hz : IsPoly P.L 1 Z) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z)
    (ho : ¬ occ S ⊆ kids P.L Z) (K : Finset Blk → Sm → ℂ)
    (hK : ∀ X, ¬ X ⊆ kids P.L Z → ∀ ζ, K X ζ = 0) (ζ : Sm) :
    product S K (noiseP A g μ n φ) ζ = 0 := by
  obtain ⟨x,hx,he⟩ := not_subset.mp ho
  unfold product
  rcases mem_union.mp hx with h|h
  · obtain ⟨Y,hY,hy⟩ := mem_U.mp h
    rw [prod_eq_zero hY (hK Y (fun ht => he (ht hy)) ζ),zero_mul]
  · have ht := mt (mem_kids P.odd (i := 0) hz.2).mpr he
    exact mul_eq_zero_of_right _ (prod_eq_zero h (dif_neg ht))

lemma pulled_out (A : D.Dynamics P ε) (hz : IsPoly P.L 1 Z)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z) (w : Data A)
    (X) (hx : ¬ X ⊆ kids P.L Z) (ζ) : pulled A φ w X ζ = 0 :=
  dif_neg (fun h => hx (fun _ he => (mem_kids P.odd (i := 0) hz.2).mpr (h _ he)))

set_option maxHeartbeats 900000 in
theorem product_integrable (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ)
    (hz : IsPoly P.L 1 Z) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z)
    (ho : Ok (Tch P.L) S) (hj : Ward1.BC j)
    (K : Family A) (hK : ∀ X, fieldNorm A.S.rg.h P.κ (K X) ≠ ⊤) :
    Integrable (fun ζ => (factor A j ζ : ℂ) *
      product S (pulled A φ (values K)) (noiseP A g μ n φ) ζ) A.J.M.P := by
  by_cases hx : occ S ⊆ kids P.L Z
  swap
  · simp only [outside_product A g μ n hz φ hx _ (pulled_out A hz φ (values K)),mul_zero]
    exact integrable_zero _ _ _
  have hy := kids_level P.odd (i := 0) hz.2
  let ct := ctAt P.L ε A.J.D.cov
  have hu : ∀ x ∈ kids P.L Z, up (L := P.L) x ∈ Z :=
    fun _ h => (mem_kids P.odd (i := 0) hz.2).mp h
  let ψ := shrinkField P.odd (scalingDimension ε) hu φ
  have hi := (A.local_est.compatible_regular P.κp.le A.alpha_nonneg A.S.pos
    (hc.couplings he n) hy (h_positive A) K (fun X _ => hK X) (factor_meas A hj)
    (source_dom A hj hy) hx P.odd.pos ho ct).1 ψ
  refine hi.congr (Eventually.of_forall fun ζ => ?_)
  let θ := restrictSmooth A.S.rg.σ A.S.rg.hσ (kids P.L Z) ζ + ψ
  have h₁ (X) (hX : X ∈ S.toLeft) :
      readSub K X θ = pulled A φ (values K) X ζ := by
    have hs : X ⊆ kids P.L Z := fun x hx' => hx (mem_union_left _ (mem_U.mpr ⟨X,hX,hx'⟩))
    rw [readSub,dif_pos hs,pulled,dif_pos (fun _ h => hu _ (hs h))]
    unfold θ ψ
    rw [map_add,restrictField_restrictSmooth,restrict_shrink]; rfl
  have h₂ (l) (hl : l ∈ S.toRight) :
      singleWeight (A.input g μ n).g (A.input g μ n).m ((A.J.D.C:E3 → ℝ) 0) l θ -
      singleWeight (A.input g μ n).g (A.input g μ n).m ct l ψ = noiseP A g μ n φ l ζ := by
    have hs := hx (mem_union_right _ hl)
    rw [singleWeight,singleWeight,dif_pos hs,dif_pos hs,noiseP,fineDifference,dif_pos (hu _ hs)]
    unfold θ ψ
    rw [map_add,restrictField_restrictSmooth,restrict_shrink]; rfl
  dsimp only
  rw [mul_assoc]
  exact congrArg (_ * ·) (congrArg₂ (· * ·) (prod_congr rfl h₁) (prod_congr rfl h₂))

def colored (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z)
    (j : E3 → ℝ) (w : Data A) (X : Finset Blk) (ζ : Sm) :=
  pulled A φ (A.bulkInput g μ n) X ζ + (factor A j ζ : ℂ) * pulled A φ w X ζ

lemma factor_zero (A : D.Dynamics P ε) (ζ : Sm) : factor A 0 ζ = 1 := by
  have h := weight_zero A ζ
  change (factor A 0 ζ : ℂ) = 1 at h
  exact_mod_cast h

set_option maxHeartbeats 900000 in
theorem colored_integrable (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ)
    (hz : IsPoly P.L 1 Z) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z)
    (ho : Ok (Tch P.L) S) (hj : Ward1.BC j) (w : Center A) :
    Integrable (product S (colored A g μ n φ j w.val) (noiseP A g μ n φ)) A.J.M.P := by
  obtain ⟨K,hK⟩ := hc.represents n
  let U := perturb K (A.representative w) 1
  have hk := hc.bulk_finite he hK
  have hu (X) : fieldNorm A.S.rg.h P.κ (U X) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (fieldNorm_add_le _ _ (K X) ((A.representative w X).smul (1:ℂ)))
    exact ENNReal.add_ne_top.mpr ⟨hk X,ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Dynamics.rep_field w X)) (fieldNorm_smul_le ..)⟩
  have h₀ := product_integrable hc he n hz φ ho (located_zero ∅).1 K hk
  have h₁ := product_integrable hc he n hz φ ho hj K hk
  have h₂ := product_integrable hc he n hz φ ho hj U hu
  simp only [factor_zero,Complex.ofReal_one,one_mul] at h₀
  refine (h₀.sub h₁ |>.add h₂).congr (Eventually.of_forall fun ζ => ?_)
  let r : ℂ := factor A j ζ
  have hw (X) : Comb (origin 0 ∈ X) (1-r) r (colored A g μ n φ j w.val X ζ)
      (pulled A φ (values K) X ζ) (pulled A φ (values U) X ζ) := by
    have hkv : values (A := A) K = A.bulkInput g μ n := hK
    have e : values (A := A) U X = fun ψ => values (A := A) K X ψ + w.val X ψ := by
      funext ψ
      change K X ψ + (1:ℂ) • A.representative w X ψ = _
      rw [one_smul,congrFun (Dynamics.rep_eq w) X]; rfl
    simp only [colored,← hkv,pulled,e]
    split
    · refine ⟨fun _ => ?_,fun h => ?_⟩
      · unfold r; ring
      · simp [(Anchored.spec w).anchor X h]
    · simp [Comb]
  have h := (Comb.prod_affine (p := True) (tch_refl P.odd.pos) ho.1
    (show 1-r+r=1 by ring) hw (fun _ => trivial)).1 trivial
  simp only [Pi.add_apply,Pi.sub_apply,product,h]
  unfold r
  ring

end
end ConformalPhi4.Limit
