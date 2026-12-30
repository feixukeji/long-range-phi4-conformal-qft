/-
命题 15.5 的归纳：可变尺度铺砌 `𝒯_i` 上的活动度 `𝖪_i`。

* `Kv i`：由 `Step.Knew` 递推定义；`Kv_bulk` 是 (I1)：体的聚合物上 `𝖪_i = K_i`；
  `Kv_bd` 是范数的界，配合 `ks_sum` 就是 (I2)；
* `one_step`：对第 `i` 层未揭示的噪声积分的精确恒等式（(15.11) 从 `i` 到 `i+1`）。
-/
import ConformalPhi4.Lemma156

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ}

namespace Bulk

variable {F : Fld 𝔽 L} (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ)

/-- 第 `i` 层未揭示的胞腔：支集在 `Ω_{i+1}` 中。 -/
noncomputable def cells (i : ℕ) : Finset (B.N i).C :=
  ((mg L Om i).biUnion (B.N i).nr).filter fun c => (B.N i).bs c ⊆ mg L Om i

/-- 各块上的势：第 0 层用 `V0`（裸作用量，可以带截断），其余用体的 `V`。 -/
noncomputable def Vv (x : Blk) (φ : 𝔽) : ℝ := if x.lev = 0 then V0 x φ else B.V x φ

/-- **可变尺度的活动度** `𝖪_i`。 -/
noncomputable def Kv : ℕ → Finset Blk → 𝔽 → ℝ
  | 0, _, _ => 0
  | i + 1, Z, φ => Knew (Tch L) (cls L Om i) (tl L Om i) (SmA L ((mg L Om i).image (cls L Om i)))
      (𝔼 (B.N i)) (vS (mg L Om i) B.Vt (B.Vv V0) φ)
      (KS (B.N i) (B.cells Om i) (Kv i) φ) (PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ)
      (B.fp φ) (B.fm φ) (B.vn ((mg L Om i).image (cls L Om i)) (B.Vv V0) φ)
      (B.cst ((mg L Om i).image (cls L Om i))) Z

variable {B Om V0} {κ₀ cP R : ℝ} {i : ℕ}

lemma sdV (h : Levels L Om) (i : ℕ) :
    SD (B.N i) (tl L Om i) (fz L Om i) (mg L Om i) (cls L Om i) (B.cells Om i) (Dg L) where
  um_sub := (geom h i).u_sub
  fz_u := (geom h i).fz_u
  um_lev := fun _ hx => (mem_mg.1 hx).1
  q_um := fun _ hx => cls_mg hx
  q_off := (geom h i).fix
  sep := (geom h i).sep
  off := by
    intro x hx hxU c hc ω
    by_contra hne
    have hcb := (mem_filter.1 hc).2
    rcases mem_tl.1 hx with h1 | h1
    · obtain ⟨h2, h3, h4⟩ := mem_fz.1 h1
      have h5 := (B.N i).supp c ω x h2.le hne
      obtain ⟨_, h6, _⟩ := mem_mg.1 (hcb h5)
      obtain ⟨d, hd⟩ : ∃ d, i = x.lev + (d + 1) := ⟨i - x.lev - 1, by omega⟩
      refine h4 (descend h x d ?_)
      have h7 : i - x.lev = d + 1 := by omega
      rw [h7] at h6; rw [← hd]; exact h6
    · have h2 := (mem_act.1 h1).1
      exact hxU (hcb ((B.N i).supp_lev h2 hne))
  full := by
    intro l hl x hx hxl
    rw [image_mg h i] at hl
    have h1 : par L x.pos ∈ Om (i + 1) := by
      have := (mem_act.1 hl).2; rw [← hxl] at this; exact this
    exact mem_mg.2 ⟨hx, h.child h1, h1⟩
  fib := fun n hn => Nat.cast_le.1 ((geom h i).fib n hn)

lemma xdV (h : Levels L Om) (i : ℕ) : XD (L := L) (tl L Om i) (mg L Om i) (cls L Om i) where
  um_sub := (geom h i).u_sub
  hq := fun _ hx => cls_mg hx
  q_off := (geom h i).fix
  sep := (geom h i).sep
  fibre := by
    intro l hl
    have hl' := hl
    rw [image_mg h i] at hl
    have hlev := (mem_act.1 hl).1
    ext x
    rw [mem_filter, kids_one h.odd hlev]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : x ∈ mg L Om i := by
        by_contra h4
        rw [cls_not_mg h1 h4] at h2
        exact (geom h i).sep x h1 h4 (h2 ▸ hl')
      rw [← cls_mg h3]; exact h2
    · intro h1
      have h2 : x.lev = i := by have := hlev; rw [← h1] at this; simpa [up] using this
      have h4 : par L x.pos ∈ Om (i + 1) := by
        have := (mem_act.1 hl).2; rw [← h1] at this; exact this
      have h3 : x ∈ mg L Om i := mem_mg.2 ⟨h2, h.child h4, h4⟩
      exact ⟨mem_tl.2 (Or.inr (mg_act h3)), by rw [cls_mg h3]; exact h1⟩
  lev := ⟨i, fun l hl => by rw [image_mg h i] at hl; exact (mem_act.1 hl).1⟩
  hL := h.odd.pos

lemma tch_cls (h : Levels L Om) (i : ℕ) : ∀ x y, Tch L x y → Tch L (cls L Om i x) (cls L Om i y) :=
  (geom h i).map

/-- `𝖪_i` 支在连通的聚合物上。 -/
lemma Kv_conn (h : Levels L Om) : ∀ (i : ℕ) (Z : Finset Blk), ¬ Conn (Tch L) Z →
    B.Kv Om V0 i Z = 0
  | 0, _, _ => rfl
  | i + 1, Z, hZ => funext fun φ => by
    rw [Kv]
    refine Knew_conn (tch_cls h i) (𝔼_zero _) (fun X _ hX => ?_) (fun W hW => (mem_SmA.1 hW).2.1) hZ
    funext ω
    rw [KS, Kv_conn h i X hX]; rfl

/-- `𝖪_i` 只在 `𝒯_i` 的聚合物上不为零。 -/
lemma Kv_sub (h : Levels L Om) (i : ℕ) (Z : Finset Blk) (hZ : ¬ Z ⊆ tl L Om i) :
    B.Kv Om V0 i Z = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    funext φ
    rw [Kv, Knew, image_tl h i, 𝒮, Extraction.act, sum_eq_zero fun 𝒞 h𝒞 => ?_, mul_zero]
    · rfl
    · obtain ⟨h1, h2⟩ := mem_filter.1 h𝒞
      have h3 := mem_powerset.1 (mem_filter.1 h1).1
      refine absurd (h2 ▸ fun x hx => ?_) hZ
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hx
      have h4 := h3 ha
      rcases a with Y | l
      · simp only [inl_mem_disjSum, mem_polys] at h4
        simp only [cl, Sum.elim_inl, image_id] at hxa
        exact h4.1 hxa
      · simp only [inr_mem_disjSum] at h4
        simp only [cl, Sum.elim_inr, mem_singleton, id] at hxa
        rw [hxa]; exact h4

/-! ### (I1) -/

lemma bk_kids (h : Levels L Om) {Z : Finset Blk} (hb : Bk Om (i + 1) Z) {x : Blk}
    (hx : up (L := L) x ∈ nb Z) : x ∈ mg L Om i := by
  obtain ⟨h1, h2⟩ := mem_act.1 (hb hx)
  exact mem_mg.2 ⟨by simpa [up] using h1, h.child h2, h2⟩

/-- 体的 `Z` 附近，未揭示的胞腔就是全部胞腔。 -/
lemma cells_bulk (h : Levels L Om) {Z : Finset Blk} (hb : Bk Om (i + 1) Z) {x : Blk}
    (hx : up (L := L) x ∈ Z) (ω : (B.N i).Ω) :
    F.p x ((B.N i).fs (B.cells Om i) ω -
      (B.N i).fs ((kids L (nb Z)).biUnion (B.N i).nr) ω) = 0 := by
  have hxm : x ∈ mg L Om i := bk_kids h hb (self_nb Z hx)
  have hxl := (mem_mg.1 hxm).1
  have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl => (mem_act.1 (hb.sub hl)).1
  set p : (B.N i).C → Prop := fun c => x ∈ (B.N i).bs c with hp
  have h1 : (B.cells Om i).filter p = ((kids L (nb Z)).biUnion (B.N i).nr).filter p := by
    ext c
    simp only [mem_filter, hp]
    refine and_congr_left fun hxc => ⟨fun _ => ?_, fun _ => ?_⟩
    · exact mem_biUnion.2 ⟨x, (mem_kids h.odd (nb_lev hZl)).2 (self_nb Z hx),
        ((B.N i).mem_nr x c).2 hxc⟩
    · refine mem_filter.2 ⟨mem_biUnion.2 ⟨x, hxm, ((B.N i).mem_nr x c).2 hxc⟩, fun b hb' => ?_⟩
      refine bk_kids h hb (mem_biUnion.2 ⟨_, hx, mem_image.2 ⟨(up (L := L) b).pos,
        mem_box.2 fun k => ?_, Blk.ext ?_ rfl⟩⟩)
      · have h2 := (B.N i).range c x hxc b hb'
        have h3 : (up (L := L) b) = ⟨i + 1, (up (L := L) b).pos⟩ :=
          Blk.ext (by simp [up, (B.N i).lev c b hb']) rfl
        have h4 : (up (L := L) x) = ⟨i + 1, (up (L := L) x).pos⟩ := Blk.ext (by simp [up, hxl]) rfl
        rw [h3, h4] at h2
        have h5 := (tch_same h.odd.pos (i + 1) _ _).1 h2 k
        rw [abs_sub_comm] at h5
        have h6 : |(up (L := L) b).pos k - (up (L := L) x).pos k| ≤ 1 := by exact_mod_cast h5
        push_cast; linarith
      · simp [up, (B.N i).lev c b hb', hxl]
  have h2 := (B.N i).fs_filter (S := B.cells Om i) (ω := ω) (x := x) p
    fun c _ hc => (B.N i).supp_lev hxl hc
  have h3 := (B.N i).fs_filter (S := (kids L (nb Z)).biUnion (B.N i).nr) (ω := ω) (x := x) p
    fun c _ hc => (B.N i).supp_lev hxl hc
  rw [← h1] at h3
  refine le_antisymm ?_ (apply_nonneg _ _)
  set u := (B.N i).fs (B.cells Om i) ω
  set w := (B.N i).fs ((B.cells Om i).filter p) ω
  set v := (B.N i).fs ((kids L (nb Z)).biUnion (B.N i).nr) ω
  calc F.p x (u - v) = F.p x ((u - w) - (v - w)) := by rw [sub_sub_sub_cancel_right]
    _ ≤ F.p x (u - w) + F.p x (v - w) := map_sub_le_add _ _ _
    _ = 0 := by rw [h2, h3, add_zero]

/-- **(I1)**：体的聚合物上 `𝖪_i = K_i`。 -/
theorem Kv_bulk (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) : ∀ (i : ℕ) (Z : Finset Blk), Conn (Tch L) Z → Bk Om i Z →
      B.Kv Om V0 i Z = B.K Z := by
  intro i
  induction i with
  | zero =>
    intro Z hc hb
    refine (hB.zero Z fun ⟨j, hj, hjZ⟩ => ?_).symm
    have := lev_unique hc.1 (fun x hx => (mem_act.1 (hb.sub hx)).1) hjZ
    omega
  | succ i ih =>
    intro Z hc hb
    have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl => (mem_act.1 (hb.sub hl)).1
    have hP : IsPoly L (i + 1) Z := ⟨hc, hZl⟩
    have hA : ∀ l ∈ nb Z, l.lev = i + 1 := nb_lev hZl
    have hi := image_kids h.odd hA
    have hX := xdV h i
    have hXB := xdB h.odd hA
    have hZN : Z ⊆ (mg L Om i).image (cls L Om i) := by rw [image_mg h i]; exact hb.sub
    have hZN' : Z ⊆ (kids L (nb Z)).image (up (L := L)) := by rw [hi]; exact self_nb Z
    -- 落在 `Z` 中的块
    have hmem : ∀ x, (x ∈ tl L Om i ∧ cls L Om i x ∈ Z) → x ∈ mg L Om i ∧ up (L := L) x ∈ Z := by
      rintro x ⟨h1, h2⟩
      have h3 : x ∈ mg L Om i := by
        by_contra h4
        rw [cls_not_mg h1 h4] at h2
        exact (geom h i).sep x h1 h4 (hZN h2)
      exact ⟨h3, by rw [← cls_mg h3]; exact h2⟩
    rw [hB.succ i Z hP]
    funext φ
    rw [next_eq h.odd hP φ, Kv]
    refine Knew_local ⟨⟨by rw [image_tl h i]; exact hb.sub.trans fun x hx => mem_tl.2 (Or.inr hx),
      hZN', fun x => ?_, fun x hx hxZ => ?_, fun W hW => ?_⟩, ?_, ?_, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · constructor
      · intro h1
        obtain ⟨_, h3⟩ := hmem x h1
        exact ⟨(mem_kids h.odd hA).2 (self_nb Z h3), h3⟩
      · rintro ⟨_, h2⟩
        have h3 := bk_kids h hb (self_nb Z h2)
        exact ⟨mem_tl.2 (Or.inr (mg_act h3)), by rw [cls_mg h3]; exact h2⟩
    · exact cls_mg (hmem x ⟨hx, hxZ⟩).1
    · rw [mem_SmA, mem_SmA]
      exact and_congr_left fun _ => ⟨fun _ => hW.trans hZN', fun _ => hW.trans hZN⟩
    · intro x hx hxZ
      obtain ⟨h1, h2⟩ := hmem x ⟨hx, hxZ⟩
      rw [vS, vS, if_pos h1, if_pos ((mem_kids h.odd hA).2 (self_nb Z h2))]
    · intro 𝒴 𝒟 h𝒴 h𝒟
      refine congrArg (fun a : (B.N i).Ω → ℝ => ∫ ω, a ω ∂(B.N i).P) (funext fun ω => ?_)
      simp only [Pi.mul_apply, Finset.prod_apply]
      congr 1
      · refine prod_congr rfl fun Y hY => ?_
        have h1 : ∀ x ∈ Y, x ∈ mg L Om i ∧ up (L := L) x ∈ Z := fun x hx => hmem x (h𝒴 Y hY x hx)
        have h2 : B.Kv Om V0 i Y = B.K Y := by
          by_cases hYc : Conn (Tch L) Y
          · exact ih Y hYc (bk_mg h fun x hx => (h1 x hx).1)
          · rw [Kv_conn h i Y hYc]
            by_cases hYn : Y.Nonempty
            · exact (K_nonpoly hB hYn (fun x hx => (mem_mg.1 (h1 x hx).1).1) fun h3 => hYc h3.1).symm
            · refine (hB.zero Y fun ⟨j, _, hj⟩ => hYn hj.1.1).symm
        rw [KS, KS, h2]
        by_cases hYn : Y.Nonempty
        · refine (K_bd h.odd h.large hB hE hκ hcP hR i Y hYn
            fun x hx => (mem_mg.1 (h1 x hx).1).1).1.loc _ _ fun x hx => ?_
          rw [add_sub_add_right_eq_sub]
          exact cells_bulk h hb (h1 x hx).2 ω
        · rw [hB.zero Y fun ⟨j, _, hj⟩ => hYn hj.1.1]; rfl
      · refine prod_congr rfl fun x hx => ?_
        obtain ⟨h1, h2⟩ := hmem x (h𝒟 x hx)
        rw [PS, PS, if_pos h1, if_pos ((mem_kids h.odd hA).2 (self_nb Z h2)), Pfun, Pfun]
        congr 3
        refine (B.nice_V x).loc _ _ fun y hy => ?_
        rw [mem_singleton.1 hy, add_sub_add_right_eq_sub]
        exact cells_bulk h hb h2 ω
    all_goals
      intro l hl
      have hl1 := hZN hl
      have hl2 := hZN' hl
    · have h1 := P₃_zero (B := B) (Vo := B.Vv V0) hX hl1
        (by rw [image_mg h i]; exact (nb_mono (singleton_subset_iff.2 hl)).trans hb) φ
      have h2 := P₃_zero (B := B) (Vo := B.V) hXB hl2
        (by rw [hi]; exact nb_mono (singleton_subset_iff.2 hl)) φ
      rw [P₃, sub_eq_zero] at h1 h2
      rw [h1, h2, cst, cst, vn, vn, if_pos hl1, if_pos hl1, if_pos hl2, if_pos hl2]
    · rw [vn, vn, if_pos hl1, if_pos hl2]
    · rw [cst, cst, if_pos hl1, if_pos hl2]

/-- **(I2)**，泛函部分：`𝖪_i(Z)` 的范数不超过 `ks i Z`。 -/
theorem Kv_bd (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) : ∀ (i : ℕ), ∀ X ∈ polys (tl L Om i),
      F.Bd X (B.Kv Om V0 i X) (ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i X) := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  have h2 : (0 : ℝ) ≤ 2 ^ Dg L := pow_nonneg (by norm_num) _
  intro i
  induction i with
  | zero => intro X _; exact (normSys F).zero X
  | succ i ih =>
    intro Z hZ
    by_cases hc : Conn (Tch L) Z
    swap
    · rw [Kv_conn h _ Z hc, ks_zero hc]; exact (normSys F).zero Z
    by_cases hb : Bk Om (i + 1) Z
    · rw [Kv_bulk hB hE hκ hcP hR h _ Z hc hb, ks_bk hc hb]
      exact K_bd h.odd h.large hB hE hκ hcP hR _ Z hc.1 fun x hx => (mem_act.1 (hb.sub hx)).1
    have hest := est hE (sdV h i) (xdV h i) (Vo := B.Vv V0) hcP hR (K := B.Kv Om V0 i)
      (k := ks L Om κ₀ (2 ^ Dg L) cP (ρR R) i) ih (ks_nonneg hκ h2 hcP hρ i)
    have h5 := bd_Knew (normSys F) (tch_refl h.odd.pos) hest h2 hcP hρ (ks_nonneg hκ h2 hcP hρ i)
      (Z := Z) (by rw [image_tl h i]; exact (mem_polys.1 hZ).1) (𝔼_zero _)
    rw [ks, if_pos hc, if_neg hb, ← image_mg h i]
    exact h5

/-! ### 精确恒等式 -/

/-- 铺砌 `𝒯_i` 上的配分函数（(15.11) 的右边，不含真空能）。 -/
noncomputable def ZZ (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ) (i : ℕ) (φ : 𝔽) : ℝ :=
  gasOn (Tch L) (tl L Om i) (fun x => Real.exp (-B.Vv V0 x φ)) (fun Z => B.Kv Om V0 i Z φ)

lemma nice_Vv (hV0 : ∀ x, F.Nice {x} (V0 x)) (x : Blk) : F.Nice {x} (B.Vv V0 x) := by
  unfold Vv; split_ifs
  · exact hV0 x
  · exact B.nice_V x

/-- 第 `i` 步的真空能因子。 -/
noncomputable def cE (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (i : ℕ) : ℝ :=
  ∏ l ∈ act Om (i + 1), Real.exp (B.E0 l)

/-- **(15.11) 的一步**：对第 `i` 层未揭示的噪声积分。 -/
theorem one_step (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (hV0 : ∀ x, F.Nice {x} (V0 x)) (hV00 : ∀ x ∈ mg L Om 0, V0 x = B.V x)
    (i : ℕ) (φ : 𝔽) :
    ∫ ω, B.ZZ Om V0 i ((B.N i).fs (B.cells Om i) ω + φ) ∂(B.N i).P =
      B.cE Om i * B.ZZ Om V0 (i + 1) φ := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  have h2 : (0 : ℝ) ≤ 2 ^ Dg L := pow_nonneg (by norm_num) _
  have hSD := sdV (B := B) h i
  have hKb := Kv_bd (V0 := V0) hB hE hκ hcP hR h i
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
  have hK0 : ∀ X, X ∉ polys (tl L Om i) → B.Kv Om V0 i X = 0 := by
    intro X hX
    by_cases hXt : X ⊆ tl L Om i
    · exact Kv_conn h i X fun hc => hX (mem_polys.2 ⟨hXt, hc.1⟩)
    · exact Kv_sub h i X hXt
  have hstep := fun_step (T := Tch L) (q := cls L Om i) (Λ := tl L Om i) (tch_refl h.odd.pos)
    (fun _ _ => tch_symm) (tch_cls h i) ((B.N i).fluct (B.cells Om i))
    (vS (mg L Om i) B.Vt (B.Vv V0) φ) (K := KS (B.N i) (B.cells Om i) (B.Kv Om V0 i) φ)
    (P := PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ)
    ?_ ?_ ?_ (f := B.fp φ) (fi := B.fm φ) (fun W l => ?_)
    (Sm := SmA L ((mg L Om i).image (cls L Om i))) (fun W hW => (mem_SmA.1 hW).2.1.1)
    (fun W hW => (mem_SmA.1 hW).1.trans (geom h i).n_sub)
    (B.vn ((mg L Om i).image (cls L Om i)) (B.Vv V0) φ) (B.cst ((mg L Om i).image (cls L Om i)))
    (fun l _ => ?_)
  · have hL1 : ∀ ω, gasOn (Tch L) (tl L Om i)
        (fun x => (Pi.constRingHom (B.N i).Ω ℝ) (vS (mg L Om i) B.Vt (B.Vv V0) φ x) +
          PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x)
        (KS (B.N i) (B.cells Om i) (B.Kv Om V0 i) φ) ω =
        B.ZZ Om V0 i ((B.N i).fs (B.cells Om i) ω + φ) := by
      intro ω
      rw [ZZ, gasOn, gasOn, Finset.sum_apply]
      refine sum_congr rfl fun 𝒴 _ => ?_
      rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
      congr 1
      refine prod_congr rfl fun x hx => ?_
      have hxt := (mem_sdiff.1 hx).1
      show vS (mg L Om i) B.Vt (B.Vv V0) φ x +
        PS (B.N i) (B.cells Om i) (mg L Om i) B.V B.Vt φ x ω = _
      by_cases h3 : x ∈ mg L Om i
      · rw [vS, PS, if_pos h3, if_pos h3, Pfun, hVm x h3]; ring
      · rw [vS, PS, if_neg h3, if_neg h3, add_zero]
        refine congrArg (fun a => Real.exp (-a)) ((nice_Vv hV0 x).loc _ _ fun y hy => ?_)
        rw [mem_singleton.1 hy, map_sub_rev, add_sub_cancel_right]
        exact (B.N i).p_fs fun c hc => hSD.off x hxt h3 c hc ω
    simp only [hL1] at hstep
    refine hstep.trans ?_
    rw [image_tl h i, image_mg h i]
    congr 1
    · rw [cE]
      unfold cst
      rw [prod_ite, prod_const_one, mul_one]
      refine prod_congr ?_ fun _ _ => rfl
      ext l; simp only [mem_filter]
      exact ⟨fun h3 => h3.2, fun h3 => ⟨mem_tl.2 (Or.inr h3), h3⟩⟩
    · rw [ZZ, gasOn, gasOn]
      refine sum_congr rfl fun 𝒴 _ => ?_
      congr 1
      · refine prod_congr rfl fun l _ => ?_
        rw [vn]
        split_ifs with h3
        · have h4 := (mem_act.1 h3).1
          rw [Vv, if_neg (by omega)]
        · rfl
      · refine prod_congr rfl fun Y _ => ?_
        rw [Kv, image_mg h i]
        rfl
  · intro X
    by_cases hX : X ∈ polys (tl L Om i)
    · refine (B.N i).mem_Loc _ (hKb X hX).1 φ fun x hx c hc ω hne => ?_
      obtain ⟨b, hb, h3⟩ := hoff x ((mem_polys.1 hX).1 hx) c hc ω hne
      exact ⟨b, hb, h3 ▸ mem_image_of_mem _ hx⟩
    · have h3 : KS (B.N i) (B.cells Om i) (B.Kv Om V0 i) φ X = 0 := by
        funext ω; rw [KS, hK0 X hX]; rfl
      rw [h3]; exact Subring.zero_mem _
  · intro x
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
    by_cases h5 : 𝒟 ⊆ mg L Om i
    · rw [KS_PS φ 𝒴 h5]
      exact (core hSD (hE.B1 i) hKb (ks_nonneg hκ h2 hcP hρ i) B.nice_V B.nice_Vt hcP
        (fun x _ ζ φ f hf => hE.B4 x ζ φ f hf)
        (fun X hX => mem_polys.2 ⟨h3 X hX, h4.1 X hX⟩)
        (fun X hX Y hY hne => apart_disjoint (tch_refl h.odd.pos) (h4.2 X hX Y hY hne)) h5
        (disjoint_left.2 fun x hx => (mem_sdiff.1 (h𝒟 hx)).2) (Z := (U 𝒴 ∪ 𝒟).image (cls L Om i))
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
