import ConformalPhi4.WardLinear
import ConformalPhi4.InsStep

/-! §9.1。有限铺砌上带锚块的局部活动度空间，以及逐聚合物的线性一步。 -/

open Finset MeasureTheory
namespace ConformalPhi4.Flow.Bulk

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound
open Classical

noncomputable section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {B : Bulk F}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R : ℝ} {i : ℕ}

attribute [local irreducible] Dg

/-- 只保留含锚块的连通聚合物。每个坐标有有限的 h 界，界的数值不属于向量。 -/
def localActs (F : Fld 𝔽 L) (Om : ℕ → Finset (Fin 3 → ℤ)) (x₀ : Blk) (i : ℕ) :
    Submodule ℝ (Finset Blk → 𝔽 → ℝ) where
  carrier := {w | ∀ X, (∃ C, 0 ≤ C ∧ F.Bd X (w X) C) ∧
    (w X ≠ 0 → X ∈ polys (tl L Om i) ∧ yv L Om x₀ i ∈ X ∧ Conn (Tch L) X)}
  zero_mem' := fun X => ⟨⟨0, le_rfl, (normSys F).zero X⟩, fun hn => (hn rfl).elim⟩
  add_mem' := by
    intro w v hw hv X
    obtain ⟨⟨A,hA,ha⟩,h₁⟩ := hw X
    obtain ⟨⟨C,hC,hc⟩,h₂⟩ := hv X
    refine ⟨⟨A+C, add_nonneg hA hC, (normSys F).add ha hc⟩, fun hn => ?_⟩
    by_cases he : w X = 0
    · exact h₂ fun h' => hn (by simp [he, h'])
    · exact h₁ he
  smul_mem' := by
    intro a w hw X
    obtain ⟨⟨A,hA,ha⟩,h₁⟩ := hw X
    exact ⟨⟨|a| * A, mul_nonneg (abs_nonneg a) hA, (normSys F).smul a ha⟩,
      fun hn => h₁ fun h' => hn (by simp [h'])⟩

variable (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP)
  (hR : 2 < R) (h : Levels L Om) (h0 : x₀ ∈ act Om 0)

include hB hE hκ hcP hR h in
lemma local_Kh (w : localActs F Om x₀ i) :
    ∃ k : Finset Blk → ℝ, (∀ X, 0 ≤ k X) ∧
      ∀ X ∈ polys (tl L Om i), F.Bd X (B.Kh Om V0 x₀ i w X) (k X) := by
  choose A hA ha using fun X => (w.property X).1
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  refine ⟨fun X => if yv L Om x₀ i ∈ X then A X else
    ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i X, fun X => ?_, fun X hX => ?_⟩
  · dsimp only
    split
    · exact hA _
    · exact ks_nonneg hκ (pow_nonneg (by norm_num) _) hcP hρ i X
  · dsimp only
    unfold Kh
    split
    · exact ha X
    · exact Kv_bd hB hE hκ hcP hR h i X hX

include hB hE hκ hcP hR h in
lemma local_integrable (w : localActs F Om x₀ i) (φ : 𝔽)
    (𝒞 : Finset (Finset Blk ⊕ Blk)) (hs : 𝒞 ⊆ (polys (tl L Om i)).disjSum (tl L Om i))
    (ho : Ok (Tch L) 𝒞) :
    Integrable ((∏ X ∈ 𝒞.toLeft, KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ X) *
      ∏ x ∈ 𝒞.toRight, z0 (yv L Om x₀ i)
        (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ) x) (B.N i).P := by
  obtain ⟨k,hk,hK⟩ := local_Kh (V0 := V0) hB hE hκ hcP hR h w
  by_cases hy : yv L Om x₀ i ∈ 𝒞.toRight
  · rw [prod_eq_zero hy (z0_self _ _), mul_zero]
    exact integrable_zero _ _ _
  rw [prod_congr (rfl : 𝒞.toRight = 𝒞.toRight)
    (fun x hx => z0_ne (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ)
      (show x ≠ yv L Om x₀ i from fun e => hy (e ▸ hx)))]
  by_cases hm : 𝒞.toRight ⊆ mg L Om i
  · rw [KS_PS φ 𝒞.toLeft hm]
    obtain ⟨a,b,c,d⟩ := geo𝒞 hs (tch_refl h.odd.pos) ⟨ho,hm⟩
    exact (core (sdV h i) (hE.B1 i) hK hk B.nice_V B.nice_Vt hcP
      (fun x _ ζ φ f hf => hE.B4 x ζ φ f hf) a b c d
      (Z := supp (cl (cls L Om i)) 𝒞) (fun x hx => mem_supp_cl hx)).1 φ
  · obtain ⟨x,hx,hn⟩ := not_subset.1 hm
    have he : PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x = 0 := by
      funext ω; rw [PS, if_neg hn]; rfl
    rw [prod_eq_zero hx he, mul_zero]
    exact integrable_zero _ _ _

include hB hE hκ hcP hR h h0 in
/-- 引理 9.2 的线性性，在含锚块的每个坐标上成立。 -/
theorem LL_linear (u v : localActs F Om x₀ i) (a b : ℝ)
    {Z : Finset Blk} (hz : yv L Om x₀ (i+1) ∈ Z) (φ : 𝔽) :
    B.LL Om V0 x₀ i (a • u.val + b • v.val) Z φ =
      a * B.LL Om V0 x₀ i u Z φ + b * B.LL Om V0 x₀ i v Z φ := by
  let K := fun w => KS (B.N i) (B.cells Om i) (B.Kh Om V0 x₀ i w) φ
  let c := Pi.constRingHom (B.N i).Ω ℝ
  have hk (X) : Comb (yv L Om x₀ i ∈ X) (c a) (c b)
      (K (a • u.val + b • v.val) X) (K u X) (K v X) := by
    constructor
    · intro hx
      funext ω
      simp only [K, Pi.add_apply, Pi.mul_apply, KS, Kh, if_pos hx]
      rfl
    · intro hx
      constructor <;> funext ω <;> simp only [K, KS, Kh, if_neg hx]
  exact (Comb.knew (q := cls L Om i) (r := a) (s := b) (tch_refl h.odd.pos)
    (yv_mem h h0 i) ((B.N i).fluct (B.cells Om i)) _ (z0_self _ _) (z0_self _ _) hk
    (local_integrable (V0 := V0) hB hE hκ hcP hR h u φ)
    (local_integrable (V0 := V0) hB hE hκ hcP hR h v φ)
    (B.fp φ) (B.fm φ) (SmA L ((mg L Om i).image (cls L Om i)))
    (z0 (yv L Om x₀ (i+1)) (B.vn ((mg L Om i).image (cls L Om i)) (B.Vv V0) φ))
    (B.cst ((mg L Om i).image (cls L Om i))) (z0_self _ _) Z).1 hz

/-- 保留插入，去掉 `LL_off` 的体项。 -/
def localStep (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ)
    (x₀ : Blk) (i : ℕ) (w : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) : 𝔽 → ℝ :=
  if Z ∈ polys (tl L Om (i+1)) ∧ yv L Om x₀ (i+1) ∈ Z then B.LL Om V0 x₀ i w Z else 0

include hB hE hκ hcP hR h h0 in
theorem localStep_mem (w : localActs F Om x₀ i) :
    B.localStep Om V0 x₀ i w ∈ localActs F Om x₀ (i+1) := by
  obtain ⟨k,hk,hK⟩ := local_Kh (V0 := V0) hB hE hκ hcP hR h w
  intro Z
  unfold localStep
  split_ifs with hz
  · refine ⟨?_, fun hn => ⟨hz.1, hz.2, ?_⟩⟩
    · have hbd := LL_bd hE hcP hR h h0 i hk hK (mem_polys.1 hz.1).1
      exact ⟨_, le_max_right _ 0, (normSys F).mono hbd (le_max_left _ _)⟩
    · by_contra hnc
      apply hn
      funext φ
      rw [LL]
      refine Knew_conn (tch_cls h i) (𝔼_zero _) (fun X _ hX => ?_) (fun W hW => (mem_SmA.1 hW).2.1) hnc
      funext ω
      rw [KS, Kh]
      split
      · have he : w.val X = 0 := Classical.byContradiction fun hn' => hX ((w.property X).2 hn').2.2
        rw [he]; rfl
      · rw [Kv_conn h i X hX]; rfl
  · exact ⟨⟨0,le_rfl,(normSys F).zero Z⟩, fun hn => (hn rfl).elim⟩

/-- 无外源的局部一步线性映射。 -/
def localMap (V0 : Blk → 𝔽 → ℝ) (i : ℕ) (hB : B.IsFlow) (hE : B.Est κ₀ cP R)
    (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R) (h : Levels L Om) (h0 : x₀ ∈ act Om 0) :
    localActs F Om x₀ i →ₗ[ℝ] localActs F Om x₀ (i+1) where
  toFun w := ⟨_, localStep_mem (V0 := V0) hB hE hκ hcP hR h h0 w⟩
  map_add' u v := by
    apply Subtype.ext
    change B.localStep Om V0 x₀ i (u.val + v.val) =
      B.localStep Om V0 x₀ i u + B.localStep Om V0 x₀ i v
    funext Z φ
    simp only [localStep, Pi.add_apply]
    split_ifs with hz
    · simpa using LL_linear (V0 := V0) hB hE hκ hcP hR h h0 u v 1 1 hz.2 φ
    · simp
  map_smul' a u := by
    apply Subtype.ext
    change B.localStep Om V0 x₀ i (a • u.val) = a • B.localStep Om V0 x₀ i u
    funext Z φ
    simp only [localStep, Pi.smul_apply, smul_eq_mul]
    split_ifs with hz
    · simpa using LL_linear (V0 := V0) hB hE hκ hcP hR h h0 u u a 0 hz.2 φ
    · simp

include hB hE hκ hcP hR h h0 in
set_option maxHeartbeats 600000 in
theorem localMap_step (hV0 : ∀ x, F.Nice {x} (V0 x))
    (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x) (w : localActs F Om x₀ i) (φ : 𝔽) :
    ∫ ω, B.InsZ Om V0 x₀ i w ((B.N i).fs (B.cells Om i) ω + φ) ∂(B.N i).P =
      B.cE Om i * B.InsZ Om V0 x₀ (i+1) (localMap V0 i hB hE hκ hcP hR h h0 w) φ := by
  obtain ⟨k,hk,hK⟩ := local_Kh (V0 := V0) hB hE hκ hcP hR h w
  refine (ins_step hE hcP hR h h0 hV0 hV00 i hk hK
    (fun X hx => Classical.byContradiction fun hn => hx ((w.property X).2 hn).1) φ).trans ?_
  refine congrArg (B.cE Om i * ·) ?_
  rw [InsZ_eq h h0, InsZ_eq h h0]
  refine sum_congr rfl fun Z hZ => ?_
  change _ = B.localStep Om V0 x₀ i w Z φ * _
  rw [localStep, if_pos (mem_filter.1 hZ)]

end
end ConformalPhi4.Flow.Bulk
