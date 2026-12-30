/-
局部插入的流（引理 15.7）：定义与精确的一步。

* `yv i`：锚块，`y_0 = x₀`，`y_{i+1}` 是 `y_i` 的闭包所在的块；
* `Kh i w`：含锚块的聚合物上是插入 `w`，其余是 `𝖪_i`；
* `InsZ i w`：插入 `w` 的配分函数，是 `w` 的线性泛函；
* `LL i w`：一步映射 `𝓛 w`；`ins_step`：`∫ InsZ_i(w) = c_E · InsZ_{i+1}(𝓛 w)`；
* `LL_bd`、`LL_rest`：`𝓛 w` 与 `𝓛 w - 𝓛⁰ w` 的范数。
-/
import ConformalPhi4.InsAnchor
import ConformalPhi4.VarFlow

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ}

/-- 锚块。 -/
noncomputable def yv (L : ℕ) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) : ℕ → Blk
  | 0 => x₀
  | i + 1 => cls L Om i (yv L Om x₀ i)

lemma yv_mem {Om : ℕ → Finset (Fin 3 → ℤ)} (h : Levels L Om) {x₀ : Blk} (h0 : x₀ ∈ act Om 0) :
    ∀ i, yv L Om x₀ i ∈ tl L Om i
  | 0 => mem_tl.2 (Or.inr h0)
  | i + 1 => by rw [← image_tl h i]; exact mem_image_of_mem _ (yv_mem h h0 i)

namespace Bulk

variable {F : Fld 𝔽 L} (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) (x₀ : Blk)

/-- 含锚块的聚合物上是 `w`，其余是 `𝖪_i`。 -/
noncomputable def Kh (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (X : Finset Blk) : 𝔽 → ℝ :=
  if yv L Om x₀ i ∈ X then w X else B.Kv Om V0 i X

/-- 插入 `w` 的配分函数。 -/
noncomputable def InsZ (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (φ : 𝔽) : ℝ :=
  gasOn (Tch L) (tl L Om i) (z0 (yv L Om x₀ i) fun x => Real.exp (-B.Vv V0 x φ))
    (fun X => B.Kh Om V0 x₀ i w X φ)

/-- 一步映射 `𝓛 w`。 -/
noncomputable def LL (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  Knew (Tch L) (cls L Om i) (tl L Om i) (SmA L ((mg L Om i).image (cls L Om i)))
    (𝔼 (B.N i)) (z0 (yv L Om x₀ i) (vS (mg L Om i) B.Vt (B.Vv V0) φ))
    (KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ)
    (z0 (yv L Om x₀ i) (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ))
    (B.fp φ) (B.fm φ) (z0 (yv L Om x₀ (i + 1))
      (B.vn ((mg L Om i).image (cls L Om i)) (B.Vv V0) φ))
    (B.cst ((mg L Om i).image (cls L Om i))) Z

/-- 主项 `𝓛⁰ w`。 -/
noncomputable def LL0 (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  (∏ l ∈ Z, B.cst ((mg L Om i).image (cls L Om i)) l)⁻¹ *
    ∑ X ∈ (polys (tl L Om i)).filter (fun X => yv L Om x₀ i ∈ X ∧ X.image (cls L Om i) = Z),
      𝔼 (B.N i) (KS (B.N i) (B.cells Om i) w φ X) *
        wt (vS (mg L Om i) B.Vt (B.Vv V0) φ) (units (cls L Om i) (tl L Om i) Z \ X)

variable {B Om V0 x₀} {κ₀ cP R : ℝ} {i : ℕ}

/-- 一步的单项估计。 -/
lemma ins_est (hE : B.Est κ₀ cP R) (hcP : 0 ≤ cP) (hR : 2 < R) (h : Levels L Om)
    (h0 : x₀ ∈ act Om 0) (i : ℕ) {w : Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ} (hk : ∀ X, 0 ≤ k X)
    (hK : ∀ X ∈ polys (tl L Om i), F.Bd X (B.Kh Om V0 x₀ i w X) (k X)) :
    Step.Est F.Bd (Tch L) (cls L Om i) (tl L Om i) (fz L Om i) (mg L Om i)
      (SmA L ((mg L Om i).image (cls L Om i))) (𝔼 (B.N i))
      (fun φ => z0 (yv L Om x₀ i) (vS (mg L Om i) B.Vt (B.Vv V0) φ))
      (fun φ => KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ)
      (fun φ => z0 (yv L Om x₀ i) (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ)) B.fp B.fm
      (fun φ => z0 (yv L Om x₀ (i + 1)) (B.vn ((mg L Om i).image (cls L Om i)) (B.Vv V0) φ))
      (B.cst ((mg L Om i).image (cls L Om i))) (2 ^ Dg L) cP (ρR R) k := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  exact anchorEst (normSys F) (est hE (sdV h i) (xdV h i) (Vo := B.Vv V0) hcP hR hK hk)
    (pow_nonneg (by norm_num) _) hcP hρ hk (𝔼_zero _) (yv_mem h h0 i)

/-- `𝓛 w` 的范数。 -/
theorem LL_bd (hE : B.Est κ₀ cP R) (hcP : 0 ≤ cP) (hR : 2 < R) (h : Levels L Om)
    (h0 : x₀ ∈ act Om 0) (i : ℕ) {w : Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ} (hk : ∀ X, 0 ≤ k X)
    (hK : ∀ X ∈ polys (tl L Om i), F.Bd X (B.Kh Om V0 x₀ i w X) (k X)) {Z : Finset Blk}
    (hZ : Z ⊆ tl L Om (i + 1)) :
    F.Bd Z (B.LL Om V0 x₀ i w Z) (kNew (Tch L) (cls L Om i) (tl L Om i) (fz L Om i) (mg L Om i)
      (SmA L (act Om (i + 1))) (2 ^ Dg L) cP (ρR R) k Z) := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  rw [← image_mg h i]
  exact bd_Knew (normSys F) (tch_refl h.odd.pos) (ins_est hE hcP hR h h0 i hk hK)
    (pow_nonneg (by norm_num) _) hcP hρ hk (by rw [image_tl h i]; exact hZ) (𝔼_zero _)

/-- 余项 `𝓛 w - 𝓛⁰ w` 的范数。 -/
theorem LL_rest (hE : B.Est κ₀ cP R) (hcP : 0 ≤ cP) (hR : 2 < R) (h : Levels L Om)
    (h0 : x₀ ∈ act Om 0) (i : ℕ) {w : Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ} (hk : ∀ X, 0 ≤ k X)
    (hK : ∀ X ∈ polys (tl L Om i), F.Bd X (B.Kh Om V0 x₀ i w X) (k X)) {τ : ℝ} (hτ : 0 < τ)
    {Z : Finset Blk} (hZ : Z ∈ polys (tl L Om (i + 1))) :
    F.Bd Z (fun φ => B.LL Om V0 x₀ i w Z φ - B.LL0 Om V0 x₀ i w Z φ)
      (kNew (Tch L) (cls L Om i) (tl L Om i) (fz L Om i) (mg L Om i) (SmA L (act Om (i + 1)))
        (2 ^ Dg L) ((1 + τ) * cP) ((1 + τ) * ρR R) (kb' (yv L Om x₀ i) τ k) Z / τ) := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  have h1 := bd_rest (normSys F) hτ (tch_refl h.odd.pos) (ins_est hE hcP hR h h0 i hk hK)
    (pow_nonneg (by norm_num) _) hcP hρ hk (𝔼_zero _) (yv L Om x₀ i) (Z := Z)
    (by rw [image_tl h i]; exact hZ)
  rw [← image_mg h i]
  have h2 : ∀ φ, B.LL0 Om V0 x₀ i w Z φ = (∏ l ∈ Z, B.cst ((mg L Om i).image (cls L Om i)) l)⁻¹ *
      ∑ X ∈ (polys (tl L Om i)).filter
        (fun X => yv L Om x₀ i ∈ X ∧ X.image (cls L Om i) = Z),
        𝔼 (B.N i) (KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ X) *
          wt (z0 (yv L Om x₀ i) (vS (mg L Om i) B.Vt (B.Vv V0) φ))
            (units (cls L Om i) (tl L Om i) Z \ X) := by
    intro φ
    rw [LL0]
    congr 1
    refine sum_congr rfl fun X hX => ?_
    have h4 := (mem_filter.1 hX).2.1
    rw [wt_z0, if_neg fun h5 => (Finset.mem_sdiff.1 h5).2 h4]
    congr 2
    funext ω
    rw [KS, KS, Kh, if_pos h4]
  simp only [h2]
  exact h1

/-- 不含锚块的聚合物上，`𝓛` 给出 `𝖪_{i+1}`。 -/
lemma LL_off (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ)
    {Z : Finset Blk} (hZ : Z ⊆ tl L Om (i + 1)) (hy : yv L Om x₀ (i + 1) ∉ Z) (φ : 𝔽) :
    B.LL Om V0 x₀ i w Z φ = B.Kv Om V0 (i + 1) Z φ := by
  rw [LL, Kv]
  refine Knew_anchor (yv_mem h h0 i) (fun X hX => ?_) (by rw [image_tl h i]; exact hZ) hy
  funext ω
  rw [KS, KS, Kh, if_neg hX]

/-- **插入的一步**（引理 9.2）：对第 `i` 层未揭示的噪声积分。 -/
theorem ins_step (hE : B.Est κ₀ cP R) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (h0 : x₀ ∈ act Om 0) (hV0 : ∀ x, F.Nice {x} (V0 x))
    (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x) (i : ℕ) {w : Finset Blk → 𝔽 → ℝ}
    {k : Finset Blk → ℝ} (hk : ∀ X, 0 ≤ k X)
    (hK : ∀ X ∈ polys (tl L Om i), F.Bd X (B.Kh Om V0 x₀ i w X) (k X))
    (hw0 : ∀ X, X ∉ polys (tl L Om i) → w X = 0) (φ : 𝔽) :
    ∫ ω, B.InsZ Om V0 x₀ i w ((B.N i).fs (B.cells Om i) ω + φ) ∂(B.N i).P =
      B.cE Om i * B.InsZ Om V0 x₀ (i + 1) (B.LL Om V0 x₀ i w) φ := by
  set y := yv L Om x₀ i with hy
  have hym : y ∈ tl L Om i := yv_mem h h0 i
  have hSD := sdV (B := B) h i
  have hVm : ∀ x ∈ mg L Om i, B.Vv V0 x = B.V x := by
    intro x hx
    funext ψ
    have h1 := (mem_mg.1 hx).1
    unfold Vv; split_ifs with h3
    · have : i = 0 := by omega
      subst this; rw [hV00 x hx]
    · rfl
  have hoff : ∀ x ∈ tl L Om i, ∀ c ∈ B.cells Om i, ∀ ω, F.p x ((B.N i).ζ c ω) ≠ 0 →
      ∃ b ∈ (B.N i).bs c, up (L := L) b = cls L Om i x := by
    intro x hx c hc ω hne
    have h3 : x ∈ mg L Om i := by
      by_contra h4; exact hne (hSD.off x hx h4 c hc ω)
    exact ⟨x, (B.N i).supp_lev (mem_mg.1 h3).1 hne, (cls_mg h3).symm⟩
  have hK0 : ∀ X, X ∉ polys (tl L Om i) → B.Kh Om V0 x₀ i w X = 0 := by
    intro X hX
    rw [Kh]; split_ifs
    · exact hw0 X hX
    · by_cases hXt : X ⊆ tl L Om i
      · exact Kv_conn h i X fun hc => hX (mem_polys.2 ⟨hXt, hc.1⟩)
      · exact Kv_sub h i X hXt
  have hstep := fun_step (T := Tch L) (q := cls L Om i) (Λ := tl L Om i) (tch_refl h.odd.pos)
    (fun _ _ => tch_symm) (tch_cls h i) ((B.N i).fluct (B.cells Om i))
    (z0 y (vS (mg L Om i) B.Vt (B.Vv V0) φ))
    (K := KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ)
    (P := z0 y (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ))
    ?_ ?_ ?_ (f := B.fp φ) (fi := B.fm φ) (fun W l => ?_)
    (Sm := SmA L ((mg L Om i).image (cls L Om i))) (fun W hW => (mem_SmA.1 hW).2.1.1)
    (fun W hW => (mem_SmA.1 hW).1.trans (geom h i).n_sub)
    (z0 (yv L Om x₀ (i + 1)) (B.vn ((mg L Om i).image (cls L Om i)) (B.Vv V0) φ))
    (B.cst ((mg L Om i).image (cls L Om i))) (fun l _ => ?_)
  · have hL1 : ∀ ω, gasOn (Tch L) (tl L Om i)
        (fun x => (Pi.constRingHom (B.N i).Ω ℝ) (z0 y (vS (mg L Om i) B.Vt (B.Vv V0) φ) x) +
          z0 y (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ) x)
        (KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ) ω =
        B.InsZ Om V0 x₀ i w ((B.N i).fs (B.cells Om i) ω + φ) := by
      intro ω
      rw [InsZ, gasOn, gasOn, Finset.sum_apply]
      refine sum_congr rfl fun 𝒴 _ => ?_
      rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
      congr 1
      refine prod_congr rfl fun x hx => ?_
      have hxt := (Finset.mem_sdiff.1 hx).1
      show z0 y (vS (mg L Om i) B.Vt (B.Vv V0) φ) x +
        z0 y (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ) x ω = _
      by_cases hxy : x = y
      · rw [hxy, z0_self, z0_self, z0_self]; simp
      rw [z0_ne _ hxy, z0_ne _ hxy, z0_ne _ hxy]
      by_cases h3 : x ∈ mg L Om i
      · rw [vS, PS, if_pos h3, if_pos h3, Pfun, hVm x h3]; ring
      · rw [vS, PS, if_neg h3, if_neg h3, add_zero]
        refine congrArg (fun a => Real.exp (-a)) ((nice_Vv hV0 x).loc _ _ fun y hy => ?_)
        rw [mem_singleton.1 hy, map_sub_rev, add_sub_cancel_right]
        exact (B.N i).p_fs fun c hc => hSD.off x hxt h3 c hc ω
    simp only [hL1] at hstep
    refine hstep.trans ?_
    rw [image_tl h i]
    congr 1
    · rw [cE, image_mg h i]
      unfold cst
      rw [prod_ite, prod_const_one, mul_one]
      refine prod_congr ?_ fun _ _ => rfl
      ext l; simp only [mem_filter]
      exact ⟨fun h3 => h3.2, fun h3 => ⟨mem_tl.2 (Or.inr h3), h3⟩⟩
    · rw [InsZ, gasOn, gasOn]
      refine sum_congr rfl fun 𝒴 h𝒴 => ?_
      congr 1
      · refine prod_congr rfl fun l _ => ?_
        by_cases hly : l = yv L Om x₀ (i + 1)
        · rw [hly, z0_self, z0_self]
        rw [z0_ne _ hly, z0_ne _ hly, vn, image_mg h i]
        split_ifs with h3
        · have h4 := (mem_act.1 h3).1
          rw [Vv, if_neg (by omega)]
        · rfl
      · refine prod_congr rfl fun Y hY => ?_
        rw [Kh]
        split_ifs with h3
        · rfl
        · rw [← LL_off h h0 i w ((mem_fams.1 h𝒴).1 Y hY) h3]; rfl
  · intro X
    by_cases hX : X ∈ polys (tl L Om i)
    · refine (B.N i).mem_Loc _ (hK X hX).1 φ fun x hx c hc ω hne => ?_
      obtain ⟨b, hb, h3⟩ := hoff x ((mem_polys.1 hX).1 hx) c hc ω hne
      exact ⟨b, hb, h3 ▸ mem_image_of_mem _ hx⟩
    · have h3 : KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ X = 0 := by
        funext ω; rw [KS, hK0 X hX]; rfl
      rw [h3]; exact Subring.zero_mem _
  · intro x
    by_cases hxy : x = y
    · rw [hxy, z0_self]; exact Subring.zero_mem _
    rw [z0_ne _ hxy]
    by_cases hx : x ∈ mg L Om i
    · have h3 : PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x = fun ω =>
          (fun ψ => Real.exp (-B.V x ψ) - Real.exp (-B.Vt x φ)) ((B.N i).fs (B.cells Om i) ω + φ) := by
        funext ω; rw [PS, if_pos hx, Pfun]
      rw [h3]
      refine (B.N i).mem_Loc _ (X := {x}) ((B.nice_V x).neg.exp.sub (nice_const _ _)) φ
        fun y hy c hc ω hne => ?_
      rw [mem_singleton] at hy; subst hy
      obtain ⟨b, hb, h4⟩ := hoff y (mem_tl.2 (Or.inr (mg_act hx))) c hc ω hne
      exact ⟨b, hb, h4 ▸ mem_singleton_self _⟩
    · have h3 : PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x = 0 := by
        funext ω; rw [PS, if_neg hx]; rfl
      rw [h3]; exact Subring.zero_mem _
  · intro 𝒴 h𝒴 𝒟 h𝒟
    obtain ⟨h3, h4⟩ := mem_fams.1 h𝒴
    by_cases hyD : y ∈ 𝒟
    · rw [prod_eq_zero hyD (z0_self y _), mul_zero]
      exact integrable_zero _ _ _
    have hprod : ∏ x ∈ 𝒟, z0 y (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ) x =
        ∏ x ∈ 𝒟, PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x :=
      prod_congr rfl fun x hx => z0_ne _ fun he => hyD (he ▸ hx)
    rw [hprod]
    by_cases h5 : 𝒟 ⊆ mg L Om i
    · rw [KS_PS φ 𝒴 h5]
      exact (core hSD (hE.B1 i) hK hk B.nice_V B.nice_Vt hcP
        (fun x _ ζ φ f hf => hE.B4 x ζ φ f hf)
        (fun X hX => mem_polys.2 ⟨h3 X hX, h4.1 X hX⟩)
        (fun X hX Y hY hne => apart_disjoint (tch_refl h.odd.pos) (h4.2 X hX Y hY hne)) h5
        (disjoint_left.2 fun x hx => (Finset.mem_sdiff.1 (h𝒟 hx)).2) (Z := (U 𝒴 ∪ 𝒟).image (cls L Om i))
        fun x hx => mem_image_of_mem _ hx).1 φ
    · obtain ⟨x, hx, hxm⟩ := not_subset.1 h5
      have h6 : PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x = 0 := by
        funext ω; rw [PS, if_neg hxm]; rfl
      rw [prod_eq_zero hx h6, mul_zero]
      exact integrable_zero _ _ _
  · rw [fp, fm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · unfold cst; split_ifs
    · exact (Real.exp_pos _).ne'
    · exact one_ne_zero

end Bulk

end

end Flow

end ConformalPhi4
