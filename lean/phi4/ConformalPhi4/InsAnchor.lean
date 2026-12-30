/-
锚块：把一步的数据在锚块 `y` 处的权、`P` 与新权取为零。
* `anchorEst`：单项的估计不变；
* `Knew_anchor`：不含 `q y` 的聚合物上，活动度与没有插入时相同。
-/
import ConformalPhi4.InsPair
import ConformalPhi4.LocalStep

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ins

open Polymer Cluster Extraction Reblock ActBound Step

open Classical in
section

variable {ι 𝔽 R : Type*} [CommRing R]

/-- 在 `y` 处取零。 -/
noncomputable def z0 {M : Type*} [Zero M] (y : ι) (v : ι → M) (x : ι) : M := if x = y then 0 else v x

lemma z0_self {M : Type*} [Zero M] (y : ι) (v : ι → M) : z0 y v y = 0 := if_pos rfl

lemma z0_ne {M : Type*} [Zero M] {y x : ι} (v : ι → M) (h : x ≠ y) : z0 y v x = v x := if_neg h

variable {Bd : Finset ι → (𝔽 → ℝ) → ℝ → Prop}
variable {T : ι → ι → Prop} {q : ι → ι} {Λ Fz Um : Finset ι} {Sm : Finset (Finset ι)}
  {𝔼 : R → ℝ} {v : 𝔽 → ι → ℝ} {K : 𝔽 → Finset ι → R} {P : 𝔽 → ι → R}
  {f fi : 𝔽 → Finset ι → ι → ℝ} {v'' : 𝔽 → ι → ℝ} {cst : ι → ℝ} {C p ρ : ℝ} {k : Finset ι → ℝ}

lemma vL_z0 {y : ι} (hy : y ∈ Λ) (v : ι → ℝ) : vL q Λ (z0 y v) = z0 (q y) (vL q Λ v) := by
  funext l
  by_cases hl : l = q y
  · rw [hl, z0_self, vL, wt]
    exact prod_eq_zero (mem_filter.2 ⟨hy, rfl⟩) (z0_self y v)
  · rw [z0_ne _ hl, vL, vL]
    refine prod_congr rfl fun x hx => z0_ne v ?_
    rintro rfl; exact hl (mem_filter.1 hx).2.symm

lemma newW_z0 (y : ι) (w : ι → ℝ) (f : Finset ι → ι → ℝ) (S : Finset (Finset ι)) :
    newW (z0 y w) f S = z0 y (newW w f S) := by
  funext l
  by_cases hl : l = y
  · rw [hl, z0_self, newW, z0_self, zero_mul]
  · rw [z0_ne _ hl, newW, newW, z0_ne _ hl]

lemma wt_z0 {y : ι} (w : ι → ℝ) (A : Finset ι) : wt (z0 y w) A = if y ∈ A then 0 else wt w A := by
  split_ifs with h
  · exact prod_eq_zero h (z0_self y w)
  · exact prod_congr rfl fun x hx => z0_ne w fun he => h (he ▸ hx)

theorem anchorEst (hN : NormSys Bd) (h : Est Bd T q Λ Fz Um Sm 𝔼 v K P f fi v'' cst C p ρ k)
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (hk : ∀ X, 0 ≤ k X) (h𝔼 : 𝔼 0 = 0) {y : ι} (hy : y ∈ Λ) :
    Est Bd T q Λ Fz Um Sm 𝔼 (fun φ => z0 y (v φ)) K (fun φ => z0 y (P φ)) f fi
      (fun φ => z0 (q y) (v'' φ)) cst C p ρ k where
  fluct := by
    intro 𝒞 h𝒞 hV hne
    have h1 := h.fluct 𝒞 h𝒞 hV hne
    have hA0 : 0 ≤ ∏ a ∈ 𝒞, w1 Fz Um C p k a := prod_nonneg fun a _ => by
      rcases a with X | i
      · exact mul_nonneg (pow_nonneg hC _) (hk X)
      · simp only [w1, Sum.elim_inr]; split_ifs <;> positivity
    by_cases hR : y ∈ 𝒞.toRight
    · have h2 : (fun φ => wgt q T Λ 𝔼 (z0 y (v φ)) (K φ) (z0 y (P φ)) 𝒞) = 0 := by
        funext φ
        rw [wgt, prod_eq_zero hR (z0_self y (P φ)), mul_zero, h𝔼, zero_mul, ite_self]; rfl
      rw [h2]; exact hN.nonneg_bd _ hA0
    have h3 : ∀ φ, ∏ i ∈ 𝒞.toRight, z0 y (P φ) i = ∏ i ∈ 𝒞.toRight, P φ i := fun φ =>
      prod_congr rfl fun i hi => z0_ne _ fun he => hR (he ▸ hi)
    by_cases hU : y ∈ units q Λ (supp (cl q) 𝒞) \ occ 𝒞
    · have h2 : (fun φ => wgt q T Λ 𝔼 (z0 y (v φ)) (K φ) (z0 y (P φ)) 𝒞) = 0 := by
        funext φ
        rw [wgt, wt_z0, if_pos hU, mul_zero, ite_self]; rfl
      rw [h2]; exact hN.nonneg_bd _ hA0
    · have h2 : (fun φ => wgt q T Λ 𝔼 (z0 y (v φ)) (K φ) (z0 y (P φ)) 𝒞) =
          fun φ => wgt q T Λ 𝔼 (v φ) (K φ) (P φ) 𝒞 := by
        funext φ
        rw [wgt, wgt, wt_z0, if_neg hU, h3]
      rw [h2]; exact h1
  noP := by
    intro φ i hi hiU
    unfold z0; split_ifs
    · rfl
    · exact h.noP φ i hi hiU
  extrPos := by
    intro 𝒲 h𝒲 hne
    have h1 := h.extrPos 𝒲 h𝒲 hne
    simp only [vL_z0 hy, wt_z0]
    split_ifs
    · simp only [zero_mul]; exact hN.nonneg_bd _ (pow_nonneg hρ _)
    · exact h1
  extrNeg := by
    intro 𝒲 h𝒲 hne A hA
    have h1 := h.extrNeg 𝒲 h𝒲 hne A hA
    simp only [vL_z0 hy, newW_z0, wt_z0]
    split_ifs
    · simp only [zero_mul]; exact hN.nonneg_bd _ (pow_nonneg hρ _)
    · exact h1
  bdry := by
    intro l hl
    have h1 := h.bdry l hl
    simp only [P₃, vL_z0 hy, newW_z0]
    by_cases hly : l = q y
    · simp only [hly, z0_self, mul_zero, sub_zero]; exact hN.nonneg_bd _ hρ
    · simp only [z0_ne _ hly]; exact h1
  noBdry := by
    intro φ l hl hln
    simp only [P₃, vL_z0 hy, newW_z0]
    by_cases hly : l = q y
    · simp only [hly, z0_self, mul_zero, sub_zero]
    · simp only [z0_ne _ hly]; exact h.noBdry φ l hl hln
  cst_pos := h.cst_pos
  cst_ge := h.cst_ge
  cst_one := h.cst_one

/-- 不含 `q y` 的聚合物上，活动度不受插入影响。 -/
theorem Knew_anchor {𝔼 : R → ℝ} {v : ι → ℝ} {K K' : Finset ι → R} {P : ι → R}
    {f fi : Finset ι → ι → ℝ} {v'' cst : ι → ℝ} {y : ι} (hy : y ∈ Λ)
    (hK : ∀ X, y ∉ X → K' X = K X) {Z : Finset ι} (hZ : Z ⊆ Λ.image q) (hyZ : q y ∉ Z) :
    Knew T q Λ Sm 𝔼 (z0 y v) K' (z0 y P) f fi (z0 (q y) v'') cst Z =
      Knew T q Λ Sm 𝔼 v K P f fi v'' cst Z := by
  have hne : ∀ l ∈ Z, l ≠ q y := fun l hl he => hyZ (he ▸ hl)
  have hne' : ∀ x, q x ∈ Z → x ≠ y := fun x hx he => hyZ (he ▸ hx)
  refine Knew_local ⟨⟨hZ, hZ, fun _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩,
    fun x _ hx => z0_ne _ (hne' x hx), fun 𝒴 𝒟 h1 h2 => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun l hl => ?_, fun l hl => z0_ne _ (hne l hl), fun _ _ => rfl⟩
  · congr 2
    · exact prod_congr rfl fun Y hY => hK Y fun hyY => hyZ (h1 Y hY y hyY).2
    · exact prod_congr rfl fun x hx => z0_ne _ (hne' x (h2 x hx).2)
  · rw [vL_z0 hy, newW_z0, z0_ne _ (hne l hl)]

end

end Ins

end ConformalPhi4
