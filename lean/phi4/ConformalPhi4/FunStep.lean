/-
可变尺度的一步重整化群：泛函部分（命题 15.5 证明中的 (i)、(ii)，引理 9.2 的体的情形是它的特例）。

`Knew` 是一步之后的活动度，由三次归并得到。`fun_step` 是精确恒等式

  `𝔼 𝒵_Λ[ṽ + P, K] = (∏ c) · 𝒵_{Λ'}[v'', Knew]`，

`v''` 是用**一切**含该块的小集算出的（体的）新权，与 `Λ'` 中实际用到的小集之差归入 `P₃`（文稿的 `𝖣`）。
`bd_Knew` 是估计：给出单项的界（`Est`），`Knew` 的界就是 `Step.kNew`。
-/
import ConformalPhi4.NumStep

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Step

open Polymer Cluster Extraction Reblock ActBound

open Classical in
section

variable {ι R : Type*} [CommRing R]

/-! ### 精确恒等式（对固定的粗场） -/

/-- 平凡的涨落。 -/
lemma fluct_id (T : ι → ι → Prop) :
    Fluct (R := ℝ) (R' := ℝ) T (RingHom.id ℝ) id (fun _ => True) (fun _ => ⊤) where
  const := fun _ _ => rfl
  one := rfl
  int_zero := trivial
  int_add := fun _ _ => trivial
  int_const := fun _ _ _ => trivial
  add := fun _ _ => rfl
  mono := fun _ => le_rfl
  indep := fun _ _ _ _ _ => rfl

/-- 每个新块的权：其中各旧块的权之积。 -/
noncomputable def vL (q : ι → ι) (Λ : Finset ι) (v : ι → ℝ) (l : ι) : ℝ :=
  wt v (Λ.filter fun i => q i = l)

/-- 边界修正：实际的新权与 `c · v''` 之差。 -/
noncomputable def P₃ (q : ι → ι) (Λ : Finset ι) (Sm : Finset (Finset ι)) (v : ι → ℝ)
    (f : Finset ι → ι → ℝ) (v'' cst : ι → ℝ) (l : ι) : ℝ :=
  newW (vL q Λ v) f Sm l - cst l * v'' l

/-- 抽取后的活动度。 -/
noncomputable def K₂ (T : ι → ι → Prop) (q : ι → ι) (Λ : Finset ι) (Sm : Finset (Finset ι))
    (𝔼 : R → ℝ) (v : ι → ℝ) (K : Finset ι → R) (P : ι → R) (f fi : Finset ι → ι → ℝ)
    (Z : Finset ι) : ℝ :=
  extr T (Λ.image q) (vL q Λ v) (𝒮 q T T Λ 𝔼 v K P) f fi Sm Z

/-- **一步之后的活动度。** -/
noncomputable def Knew (T : ι → ι → Prop) (q : ι → ι) (Λ : Finset ι) (Sm : Finset (Finset ι))
    (𝔼 : R → ℝ) (v : ι → ℝ) (K : Finset ι → R) (P : ι → R) (f fi : Finset ι → ι → ℝ)
    (v'' cst : ι → ℝ) (Z : Finset ι) : ℝ :=
  (∏ l ∈ Z, cst l)⁻¹ * 𝒮 id T T (Λ.image q) id (fun l => cst l * v'' l)
    (K₂ T q Λ Sm 𝔼 v K P f fi) (P₃ q Λ Sm v f v'' cst) Z

/-- 提出常数因子。 -/
lemma gasOn_const (T : ι → ι → Prop) (hrefl : ∀ x, T x x) (Λ : Finset ι) (v cst : ι → ℝ)
    (hc : ∀ l ∈ Λ, cst l ≠ 0) (A : Finset ι → ℝ) :
    gasOn T Λ (fun l => cst l * v l) A =
      (∏ l ∈ Λ, cst l) * gasOn T Λ v (fun Z => (∏ l ∈ Z, cst l)⁻¹ * A Z) := by
  rw [gasOn, gasOn, mul_sum]
  refine sum_congr rfl fun 𝒴 h𝒴 => ?_
  obtain ⟨h1, h2⟩ := mem_fams.1 h𝒴
  have h3 : ∏ l ∈ Λ, cst l = (∏ l ∈ Λ \ U 𝒴, cst l) * ∏ Y ∈ 𝒴, ∏ l ∈ Y, cst l := by
    have h4 : U 𝒴 ⊆ Λ := fun x hx => by
      obtain ⟨Y, hY, hxY⟩ := mem_U.1 hx; exact h1 Y hY hxY
    rw [← prod_sdiff h4]
    congr 1
    exact wt_U hrefl cst h2
  have h5 : ∀ Y ∈ 𝒴, (∏ l ∈ Y, cst l) ≠ 0 := fun Y hY =>
    prod_ne_zero_iff.2 fun l hl => hc l (h1 Y hY hl)
  rw [h3, prod_mul_distrib, prod_mul_distrib, prod_inv_distrib]
  have h6 : (∏ Y ∈ 𝒴, ∏ l ∈ Y, cst l) ≠ 0 := prod_ne_zero_iff.2 h5
  field_simp

/-- **一步的精确恒等式。** -/
theorem fun_step {T : ι → ι → Prop} {q : ι → ι} {Λ : Finset ι} (hrefl : ∀ x, T x x)
    (hsymm : ∀ x y, T x y → T y x) (hq : ∀ x y, T x y → T (q x) (q y)) {c : ℝ →+* R} {𝔼 : R → ℝ}
    {Int : R → Prop} {Loc : Finset ι → Subring R} (hE : Fluct T c 𝔼 Int Loc) (v : ι → ℝ)
    {K : Finset ι → R} {P : ι → R} (hK : ∀ X, K X ∈ Loc (X.image q)) (hP : ∀ i, P i ∈ Loc {q i})
    (hInt : ∀ 𝒴 ∈ fams T Λ, ∀ 𝒟 ⊆ Λ \ U 𝒴, Int ((∏ Y ∈ 𝒴, K Y) * ∏ i ∈ 𝒟, P i))
    {f fi : Finset ι → ι → ℝ} (hf : ∀ W l, f W l * fi W l = 1) {Sm : Finset (Finset ι)}
    (hS : ∀ W ∈ Sm, W.Nonempty) (hSΛ : ∀ W ∈ Sm, W ⊆ Λ.image q) (v'' cst : ι → ℝ)
    (hcst : ∀ l ∈ Λ.image q, cst l ≠ 0) :
    𝔼 (gasOn T Λ (fun i => c (v i) + P i) K) =
      (∏ l ∈ Λ.image q, cst l) *
        gasOn T (Λ.image q) v'' (Knew T q Λ Sm 𝔼 v K P f fi v'' cst) := by
  rw [rg_step hrefl hsymm hsymm hq hE v hK hP Λ hInt hf hS hSΛ]
  have h1 : gasOn T (Λ.image q) (newW (fun l => wt v (Λ.filter fun i => q i = l)) f Sm)
      (extr T (Λ.image q) (fun l => wt v (Λ.filter fun i => q i = l)) (𝒮 q T T Λ 𝔼 v K P) f fi Sm) =
      gasOn T (Λ.image q) (fun l => (RingHom.id ℝ) (cst l * v'' l) + P₃ q Λ Sm v f v'' cst l)
        (K₂ T q Λ Sm 𝔼 v K P f fi) := by
    congr 1
    funext l
    simp only [RingHom.id_apply, P₃]
    rw [add_sub_cancel]; rfl
  have h2 := reblock (q := (id : ι → ι)) (T := T) (T' := T) hrefl hsymm hsymm (fun _ _ h => h)
    (fluct_id T) (fun l => cst l * v'' l) (K := K₂ T q Λ Sm 𝔼 v K P f fi)
    (P := P₃ q Λ Sm v f v'' cst) (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (Λ.image q) (fun _ _ _ _ => trivial)
  rw [h1]
  refine h2.trans ?_
  have h3 : (Λ.image q).image id = Λ.image q := image_id
  have h4 : gasOn T ((Λ.image q).image id)
      (fun l => wt (fun l => cst l * v'' l) ((Λ.image q).filter fun i => id i = l))
      (𝒮 id T T (Λ.image q) id (fun l => cst l * v'' l) (K₂ T q Λ Sm 𝔼 v K P f fi)
        (P₃ q Λ Sm v f v'' cst)) =
      gasOn T (Λ.image q) (fun l => cst l * v'' l)
        (𝒮 id T T (Λ.image q) id (fun l => cst l * v'' l) (K₂ T q Λ Sm 𝔼 v K P f fi)
          (P₃ q Λ Sm v f v'' cst)) := by
    rw [h3, gasOn, gasOn]
    refine sum_congr rfl fun 𝒴 _ => ?_
    congr 1
    refine prod_congr rfl fun l hl => ?_
    have h5 : (Λ.image q).filter (fun i => id i = l) = {l} := by
      ext x
      simp only [mem_filter, id, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_sdiff.1 hl).1, h⟩⟩
    rw [h5, wt, prod_singleton]
  rw [h4, gasOn_const T hrefl _ _ _ hcst]
  rfl

end

end Step

end ConformalPhi4
