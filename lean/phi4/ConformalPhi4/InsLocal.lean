/-
**局部性**：两个水平族 `Om`、`Om'` 在锚块附近都是体时，插入的流 `w_i` 与提出的常数 `a_i` 相同。

* `wS_local`：`Z` 在两族中都是体的，则 `w_{i+1}(Z)` 相同；
* `dc_local`：锚块的第 `i+2` 层祖先在两族中都活跃，则 `a_i` 相同。
-/
import ConformalPhi4.InsContract

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

lemma yv_act_iff {Om : ℕ → Finset (Fin 3 → ℤ)} (h : Levels L Om) {x₀ : Blk} (h0 : x₀ ∈ act Om 0)
    (i : ℕ) : yv L Om x₀ (i + 1) ∈ act Om (i + 1) ↔ yv L Om x₀ i ∈ mg L Om i := by
  constructor
  · intro h1
    by_contra h2
    rw [yv, cls_not_mg (yv_mem h h0 i) h2] at h1
    have h3 := (mem_act.1 h1).1
    rcases mem_tl.1 (yv_mem h h0 i) with h4 | h4
    · have := (mem_fz.1 h4).1; omega
    · have := (mem_act.1 h4).1; omega
  · intro h1
    rw [yv, ← image_mg h i]; exact mem_image_of_mem _ h1

lemma yv_up {Om : ℕ → Finset (Fin 3 → ℤ)} (h : Levels L Om) {x₀ : Blk} (h0 : x₀ ∈ act Om 0)
    {i : ℕ} (h1 : yv L Om x₀ (i + 1) ∈ act Om (i + 1)) :
    yv L Om x₀ (i + 1) = up (L := L) (yv L Om x₀ i) ∧ yv L Om x₀ i ∈ act Om i := by
  have h2 := (yv_act_iff h h0 i).1 h1
  exact ⟨by rw [yv, cls_mg h2], mg_act h2⟩

lemma yv_down {Om : ℕ → Finset (Fin 3 → ℤ)} (h : Levels L Om) {x₀ : Blk} (h0 : x₀ ∈ act Om 0)
    {j : ℕ} (h1 : yv L Om x₀ j ∈ act Om j) : ∀ i ≤ j, yv L Om x₀ i ∈ act Om i := by
  induction j with
  | zero => intro i hi; rw [Nat.le_zero.1 hi]; exact h1
  | succ j ih =>
    intro i hi
    rcases Nat.le_succ_iff.1 hi with h2 | h2
    · exact ih (yv_up h h0 h1).2 i h2
    · rw [h2]; exact h1

lemma yv_eq {Om Om' : ℕ → Finset (Fin 3 → ℤ)} (h : Levels L Om) (h' : Levels L Om') {x₀ : Blk}
    (h0 : x₀ ∈ act Om 0) (h0' : x₀ ∈ act Om' 0) : ∀ i, yv L Om x₀ i ∈ act Om i →
      yv L Om' x₀ i ∈ act Om' i → yv L Om x₀ i = yv L Om' x₀ i
  | 0, _, _ => rfl
  | i + 1, h1, h2 => by
    obtain ⟨h3, h4⟩ := yv_up h h0 h1
    obtain ⟨h5, h6⟩ := yv_up h' h0' h2
    rw [h3, h5, yv_eq h h' h0 h0' i h4 h6]

/-- 含锚块的小聚合物，连同它的闭包的邻域，都在深处。 -/
lemma small_deep {Om : ℕ → Finset (Fin 3 → ℤ)} (h : Levels L Om) {i : ℕ} {X : Finset Blk} {y : Blk}
    (hX : ∀ x ∈ X, x.lev = i) (hc : Conn (Tch L) X) (h8 : X.card ≤ 8) (hyX : y ∈ X)
    (hy : up (L := L) (up (L := L) y) ∈ act Om (i + 2)) :
    X ⊆ mg L Om i ∧ Bk Om (i + 1) (X.image (up (L := L))) := by
  have hL := h.large
  have hy2 := (mem_act.1 hy).2
  have hLp : (0 : ℤ) < L := by omega
  have hLz : (180 : ℤ) ≤ L := by exact_mod_cast hL
  have h2 : Bk Om (i + 1) (X.image (up (L := L))) := by
    intro z hz
    obtain ⟨l, hl, hz⟩ := mem_biUnion.1 hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
    refine mem_act.2 ⟨by simp [up, hX x hx], h.nest (i + 1) _ hy2 a fun k => ?_⟩
    have h3 := small_near h.odd.pos hc h8 hX hyX hx k
    have h4 : |par L x.pos k - par L y.pos k| ≤ 1 := par_near hLp (by linarith)
    have h5 := mem_box.1 ha k
    have h6 := par_bound h.odd (par L y.pos k)
    have h7 : |a k - L * par L (par L y.pos) k| ≤ |a k - par L x.pos k| +
        |par L x.pos k - par L y.pos k| + |par L y.pos k - L * par L (par L y.pos) k| := by
      have e1 : a k - L * par L (par L y.pos) k = (a k - par L x.pos k) +
        (par L x.pos k - par L y.pos k) + (par L y.pos k - L * par L (par L y.pos) k) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h8 : |a k - par L x.pos k| ≤ 14 := h5
    have h9 : 2 * |par L y.pos k - L * par L (par L y.pos) k| ≤ L - 1 := h6
    have h10 : |a k - L * par L (par L y.pos) k| ≤ 10 * L := by linarith
    exact h10
  refine ⟨fun x hx => ?_, h2⟩
  have h3 := (mem_act.1 (h2.sub (mem_image_of_mem _ hx))).2
  exact mem_mg.2 ⟨hX x hx, h.child h3, h3⟩

namespace Bulk

variable {B : Bulk F} {Om Om' : ℕ → Finset (Fin 3 → ℤ)} {V0 V0' : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ M₁ M a β n T τ : ℝ} {i : ℕ} {w w' : Finset Blk → 𝔽 → ℝ}

attribute [local irreducible] Dg

/-- 两族中的涨落场在公共的体处相同。 -/
lemma cells_two (h : Levels L Om) (h' : Levels L Om') {Z : Finset Blk} (hb : Bk Om (i + 1) Z)
    (hb' : Bk Om' (i + 1) Z) {x : Blk} (hx : up (L := L) x ∈ Z) (ω : (B.N i).Ω) :
    F.p x ((B.N i).fs (B.cells Om i) ω - (B.N i).fs (B.cells Om' i) ω) = 0 := by
  have h1 := cells_bulk (B := B) h hb hx ω
  have h2 := cells_bulk (B := B) h' hb' hx ω
  refine le_antisymm ?_ (apply_nonneg _ _)
  set u := (B.N i).fs (B.cells Om i) ω
  set u' := (B.N i).fs (B.cells Om' i) ω
  set v := (B.N i).fs ((kids L (nb Z)).biUnion (B.N i).nr) ω
  calc F.p x (u - u') = F.p x ((u - v) - (u' - v)) := by rw [sub_sub_sub_cancel_right]
    _ ≤ F.p x (u - v) + F.p x (u' - v) := map_sub_le_add _ _ _
    _ = 0 := by rw [h1, h2, add_zero]

/-- 含 `l` 的小集。 -/
lemma sm_eq (h : Levels L Om) (i : ℕ) {l : Blk} (hl : l ∈ act Om (i + 1))
    (hs : nb {l} ⊆ act Om (i + 1)) :
    (SmA L ((mg L Om i).image (cls L Om i))).filter (fun W => l ∈ W) = sm L l := by
  rw [← (xdV h i).filter_eq l]
  refine filter_eq_self.2 fun W hW => ?_
  obtain ⟨h2, h3, h4⟩ := mem_SmA.1 (mem_filter.1 hW).1
  exact mem_SmA.2 ⟨h2.trans (by rw [image_mg h i]; exact hs), h3, h4⟩

/-- `𝓛 w` 的局部性。 -/
lemma LL_local (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (h' : Levels L Om') (h0 : x₀ ∈ act Om 0) (h0' : x₀ ∈ act Om' 0)
    (hy : yv L Om x₀ (i + 1) ∈ act Om (i + 1)) (hy' : yv L Om' x₀ (i + 1) ∈ act Om' (i + 1))
    (hw : ∀ Y, yv L Om x₀ i ∈ Y → Bk Om i Y → Bk Om' i Y → w Y = w' Y)
    (hn : ∀ Y, yv L Om x₀ i ∈ Y → Y ⊆ act Om i → F.Nice Y (w Y)) {Z : Finset Blk}
    (hb : Bk Om (i + 1) Z) (hb' : Bk Om' (i + 1) Z) :
    B.LL Om V0 x₀ i w Z = B.LL Om' V0' x₀ i w' Z := by
  have e1 := yv_eq h h' h0 h0' (i + 1) hy hy'
  have e0 := yv_eq h h' h0 h0' i (yv_up h h0 hy).2 (yv_up h' h0' hy').2
  have hZN : Z ⊆ (mg L Om i).image (cls L Om i) := by rw [image_mg h i]; exact hb.sub
  have hZN' : Z ⊆ (mg L Om' i).image (cls L Om' i) := by rw [image_mg h' i]; exact hb'.sub
  have hmem : ∀ {Om : ℕ → Finset (Fin 3 → ℤ)}, Levels L Om → Bk Om (i + 1) Z → ∀ x,
      (x ∈ tl L Om i ∧ cls L Om i x ∈ Z) → x ∈ mg L Om i ∧ up (L := L) x ∈ Z := by
    rintro Om h hb x ⟨h1, h2⟩
    have h3 : x ∈ mg L Om i := by
      by_contra h4
      rw [cls_not_mg h1 h4] at h2
      exact (geom h i).sep x h1 h4 (by rw [image_mg h i]; exact hb.sub h2)
    exact ⟨h3, by rw [← cls_mg h3]; exact h2⟩
  have hmem' : ∀ {Om : ℕ → Finset (Fin 3 → ℤ)}, Levels L Om → Bk Om (i + 1) Z → ∀ x,
      up (L := L) x ∈ Z → x ∈ mg L Om i ∧ x ∈ tl L Om i ∧ cls L Om i x = up (L := L) x := by
    intro Om h hb x hx
    have h3 := bk_kids h hb (self_nb Z hx)
    exact ⟨h3, mem_tl.2 (Or.inr (mg_act h3)), cls_mg h3⟩
  funext φ
  rw [LL, LL, ← e1, ← e0]
  have hvS : ∀ x ∈ tl L Om i, cls L Om i x ∈ Z →
      z0 (yv L Om x₀ i) (vS (mg L Om i) B.Vt (B.Vv V0) φ) x =
        z0 (yv L Om x₀ i) (vS (mg L Om' i) B.Vt (B.Vv V0') φ) x := by
    intro x hx hxZ
    obtain ⟨h1, h2⟩ := hmem h hb x ⟨hx, hxZ⟩
    have h3 := (hmem' h' hb' x h2).1
    by_cases h4 : x = yv L Om x₀ i
    · rw [h4, z0_self, z0_self]
    · rw [z0_ne _ h4, z0_ne _ h4, vS, vS, if_pos h1, if_pos h3]
  have hgeo : AgreeG (cls L Om i) (cls L Om' i) (tl L Om i) (tl L Om' i)
      (SmA L ((mg L Om i).image (cls L Om i))) (SmA L ((mg L Om' i).image (cls L Om' i))) Z := by
    refine ⟨by rw [image_tl h i]; exact hb.sub.trans fun x hx => mem_tl.2 (Or.inr hx),
      by rw [image_tl h' i]; exact hb'.sub.trans fun x hx => mem_tl.2 (Or.inr hx),
      fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x hx hxZ => ?_, fun W hW => ?_⟩
    · have h1 := (hmem h hb x hx).2
      obtain ⟨_, h2, h3⟩ := hmem' h' hb' x h1
      exact ⟨h2, by rw [h3]; exact h1⟩
    · have h1 := (hmem h' hb' x hx).2
      obtain ⟨_, h2, h3⟩ := hmem' h hb x h1
      exact ⟨h2, by rw [h3]; exact h1⟩
    · have h1 := (hmem h hb x ⟨hx, hxZ⟩).2
      rw [(hmem' h hb x h1).2.2, (hmem' h' hb' x h1).2.2]
    · rw [mem_SmA, mem_SmA]
      exact and_congr_left fun _ => ⟨fun _ => hW.trans hZN', fun _ => hW.trans hZN⟩
  refine Knew_local ⟨hgeo, hvS, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro 𝒴 𝒟 h𝒴 h𝒟
    refine congrArg (fun a : (B.N i).Ω → ℝ => ∫ ω, a ω ∂(B.N i).P) (funext fun ω => ?_)
    simp only [Pi.mul_apply, Finset.prod_apply]
    congr 1
    · refine prod_congr rfl fun Y hY => ?_
      have h1 : ∀ x ∈ Y, x ∈ mg L Om i ∧ up (L := L) x ∈ Z := fun x hx => hmem h hb x (h𝒴 Y hY x hx)
      have h1' : ∀ x ∈ Y, x ∈ mg L Om' i := fun x hx => (hmem' h' hb' x (h1 x hx).2).1
      have hbY : Bk Om i Y := bk_mg h fun x hx => (h1 x hx).1
      have hbY' : Bk Om' i Y := bk_mg h' h1'
      have hzero : ∀ x ∈ Y, F.p x ((B.N i).fs (B.cells Om i) ω + φ -
          ((B.N i).fs (B.cells Om' i) ω + φ)) = 0 := fun x hx => by
        rw [add_sub_add_right_eq_sub]
        exact cells_two h h' hb hb' (h1 x hx).2 ω
      rw [KS, KS, Kh, Kh, ← e0]
      by_cases hyY : yv L Om x₀ i ∈ Y
      · rw [if_pos hyY, if_pos hyY, ← hw Y hyY hbY hbY']
        exact (hn Y hyY hbY.sub).loc _ _ hzero
      · rw [if_neg hyY, if_neg hyY]
        by_cases hYc : Conn (Tch L) Y
        · rw [Kv_bulk hB hE hκ hcP hR h i Y hYc hbY, Kv_bulk hB hE hκ hcP hR h' i Y hYc hbY']
          exact (K_bd h.odd h.large hB hE hκ hcP hR i Y hYc.1
            fun x hx => (mem_mg.1 (h1 x hx).1).1).1.loc _ _ hzero
        · rw [Kv_conn h i Y hYc, Kv_conn h' i Y hYc]; rfl
    · refine prod_congr rfl fun x hx => ?_
      obtain ⟨h1, h2⟩ := hmem h hb x (h𝒟 x hx)
      have h3 := (hmem' h' hb' x h2).1
      by_cases h4 : x = yv L Om x₀ i
      · rw [h4, z0_self, z0_self]
      rw [z0_ne _ h4, z0_ne _ h4, PS, PS, if_pos h1, if_pos h3, Pfun, Pfun]
      congr 3
      refine (B.nice_V x).loc _ _ fun y hy => ?_
      rw [mem_singleton.1 hy, add_sub_add_right_eq_sub]
      exact cells_two h h' hb hb' h2 ω
  all_goals
    intro l hl
    have hl1 := hb.sub hl
    have hl2 := hb'.sub hl
  · have hs := (nb_mono (singleton_subset_iff.2 hl)).trans hb
    have hs' := (nb_mono (singleton_subset_iff.2 hl)).trans hb'
    rw [newW, newW, sm_eq h i hl1 hs, sm_eq h' i hl2 hs', vL, vL, ← hgeo.fiber hl]
    congr 1
    refine prod_congr rfl fun x hx => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    exact hvS x h3 (by rw [h4]; exact hl)
  · by_cases h4 : l = yv L Om x₀ (i + 1)
    · rw [h4, z0_self, z0_self]
    rw [z0_ne _ h4, z0_ne _ h4, vn, vn, if_pos (hZN hl), if_pos (hZN' hl)]
  · rw [cst, cst, if_pos (hZN hl), if_pos (hZN' hl)]

/-- 单位活动度的局部性。 -/
lemma unitF_local (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (h' : Levels L Om') {Z₀ Z : Finset Blk} (hi : 1 ≤ i)
    (hb : Bk Om i Z) (hb' : Bk Om' i Z) (φ : 𝔽) :
    B.unitF Om V0 i Z₀ Z φ = B.unitF Om' V0' i Z₀ Z φ := by
  have key : ∀ (Om : ℕ → Finset (Fin 3 → ℤ)) (𝒜 : Finset (Finset Blk)), Bk Om i Z →
      (𝒜 ∈ (fat (Tch L) (tl L Om i) Z₀).filter (fun 𝒜 => Z₀ ∪ U 𝒜 = Z) ↔
        𝒜 ∈ (fat (Tch L) Z Z₀).filter (fun 𝒜 => Z₀ ∪ U 𝒜 = Z)) := by
    intro Om 𝒜 hb
    simp only [mem_filter, fat, mem_fams]
    refine and_congr_left fun hU => and_congr_left fun _ => and_congr_left fun _ =>
      ⟨fun _ Y hY x hx => hU ▸ mem_union_right _ (mem_U.2 ⟨Y, hY, hx⟩),
        fun h1 Y hY => (h1 Y hY).trans (hb.sub.trans fun x hx => mem_tl.2 (Or.inr hx))⟩
  have hlev : ∀ l ∈ Z, l.lev = i := fun l hl => (mem_act.1 (hb.sub hl)).1
  have side : ∀ (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ), Levels L Om → Bk Om i Z →
      B.unitF Om V0 i Z₀ Z φ = ∑ 𝒜 ∈ (fat (Tch L) Z Z₀).filter (fun 𝒜 => Z₀ ∪ U 𝒜 = Z),
        (∏ l ∈ Z₀ \ U 𝒜, Real.exp (-B.V l φ)) * ∏ Y ∈ 𝒜, if Conn (Tch L) Y then B.K Y φ else 0 := by
    intro Om V0 h hb
    unfold unitF unitA
    refine sum_congr (Finset.ext fun 𝒜 => key Om 𝒜 hb) fun 𝒜 h𝒜 => ?_
    obtain ⟨h1, h3⟩ := mem_filter.1 h𝒜
    have h2 := (mem_fams.1 (mem_filter.1 h1).1).1
    congr 1
    · refine prod_congr rfl fun l hl => ?_
      have h4 : l.lev = i := hlev l (h3 ▸ mem_union_left _ (Finset.mem_sdiff.1 hl).1)
      have h5 : ¬ l.lev = 0 := by omega
      show Real.exp (-B.Vv V0 l φ) = _
      rw [Vv, if_neg h5]
    · refine prod_congr rfl fun Y hY => ?_
      show B.Kv Om V0 i Y φ = _
      by_cases hYc : Conn (Tch L) Y
      · rw [if_pos hYc, Kv_bulk hB hE hκ hcP hR h i Y hYc ((nb_mono (h2 Y hY)).trans hb)]
      · rw [if_neg hYc, Kv_conn h i Y hYc]; rfl
  rw [side Om V0 h hb, side Om' V0' h' hb']

/-- 单位活动度的支集。 -/
lemma unitF_sub {Z₀ Z : Finset Blk} (h1 : ¬ Z₀ ⊆ Z) (φ : 𝔽) : B.unitF Om V0 i Z₀ Z φ = 0 := by
  rw [unitF, unitA]
  refine sum_eq_zero fun 𝒜 h𝒜 => absurd ?_ h1
  rw [← (mem_filter.1 h𝒜).2]; exact subset_union_left

/-- 提出的常数的局部性。 -/
lemma aX_local (h : Levels L Om) (h' : Levels L Om') {X : Finset Blk}
    (hb : Bk Om (i + 1) (X.image (up (L := L)))) (hb' : Bk Om' (i + 1) (X.image (up (L := L))))
    (hw : w X = w' X) (hn : F.Nice X (w X)) : B.aX Om i w X = B.aX Om' i w' X := by
  rw [aX, aX, ← hw]
  congr 1
  refine congrArg (fun a : (B.N i).Ω → ℝ => ∫ ω, a ω ∂(B.N i).P) (funext fun ω => ?_)
  refine hn.loc _ _ fun x hx => ?_
  rw [add_sub_add_right_eq_sub]
  exact cells_two h h' hb hb' (mem_image_of_mem _ hx) ω

/-- **插入的流的局部性。** -/
theorem wS_local (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀) (hcP : 0 ≤ cP) (hR : 2 < R)
    (h : Levels L Om) (h' : Levels L Om') (h0 : x₀ ∈ act Om 0) (h0' : x₀ ∈ act Om' 0)
    (hy : yv L Om x₀ (i + 1) ∈ act Om (i + 1)) (hy' : yv L Om' x₀ (i + 1) ∈ act Om' (i + 1))
    (hw : ∀ Y, yv L Om x₀ i ∈ Y → Bk Om i Y → Bk Om' i Y → w Y = w' Y)
    (hn : ∀ Y, yv L Om x₀ i ∈ Y → Y ⊆ act Om i → F.Nice Y (w Y)) {Z : Finset Blk}
    (hb : Bk Om (i + 1) Z) (hb' : Bk Om' (i + 1) Z) :
    B.wS Om V0 x₀ i T w Z = B.wS Om' V0' x₀ i T w' Z := by
  funext φ
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · rw [wS, wS, if_neg fun h1 => not_nonempty_empty (mem_polys.1 h1).2,
      if_neg fun h1 => not_nonempty_empty (mem_polys.1 h1).2]
  have e0 := yv_eq h h' h0 h0' i (yv_up h h0 hy).2 (yv_up h' h0' hy').2
  rw [wS, wS, if_pos (mem_polys.2 ⟨hb.sub.trans fun x hx => mem_tl.2 (Or.inr hx), hne⟩),
    if_pos (mem_polys.2 ⟨hb'.sub.trans fun x hx => mem_tl.2 (Or.inr hx), hne⟩),
    LL_local (V0' := V0') (w' := fun X φ => T * w' X φ) hB hE hκ hcP hR h h' h0 h0' hy hy'
      (fun Y h1 h2 h3 => by rw [hw Y h1 h2 h3])
      (fun Y h1 h2 => (nice_const Y T).mul (hn Y h1 h2)) hb hb']
  congr 1
  have key : ∀ {Om : ℕ → Finset (Fin 3 → ℤ)} (V0 : Blk → 𝔽 → ℝ) (w : Finset Blk → 𝔽 → ℝ),
      ∑ X ∈ Sg L Om x₀ i, B.aX Om i w X * B.unitF Om V0 (i + 1) (X.image (up (L := L))) Z φ =
      ∑ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) ⊆ Z),
        B.aX Om i w X * B.unitF Om V0 (i + 1) (X.image (up (L := L))) Z φ := by
    intro Om V0 w
    rw [sum_filter]
    refine sum_congr rfl fun X _ => ?_
    split_ifs with h1
    · rfl
    · rw [unitF_sub h1, mul_zero]
  rw [key V0 w, key V0' w']
  have hSg : ∀ {Om Om' : ℕ → Finset (Fin 3 → ℤ)}, Levels L Om' → Bk Om' (i + 1) Z →
      yv L Om x₀ i = yv L Om' x₀ i → ∀ X ∈ (Sg L Om x₀ i).filter (fun X => X.image (up (L := L)) ⊆ Z),
        X ∈ (Sg L Om' x₀ i).filter (fun X => X.image (up (L := L)) ⊆ Z) := by
    intro Om Om' h' hb' e0 X hX
    obtain ⟨h1, h2⟩ := mem_filter.1 hX
    obtain ⟨h3, h4, _, h6, h7⟩ := mem_filter.1 h1
    have h8 : X ⊆ mg L Om' i := fun x hx =>
      bk_kids h' hb' (self_nb Z (h2 (mem_image_of_mem _ hx)))
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_polys.2 ⟨fun x hx => mem_tl.2 (Or.inr (mg_act (h8 hx))),
      h7.1⟩, e0 ▸ h4, h8, h6, h7⟩, h2⟩
  refine sum_congr (Subset.antisymm (hSg h' hb' e0) (hSg h hb e0.symm)) fun X hX' => ?_
  have hX := hSg h hb e0.symm X hX'
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  obtain ⟨h3, h4, h5, _, _⟩ := mem_filter.1 h1
  have h5' : X ⊆ mg L Om' i := fun x hx =>
    bk_kids h' hb' (self_nb Z (h2 (mem_image_of_mem _ hx)))
  rw [unitF_local (V0' := V0') hB hE hκ hcP hR h h' (by omega) hb hb' φ,
    aX_local h h' ((nb_mono h2).trans hb) ((nb_mono h2).trans hb')
      (hw X h4 (bk_mg h h5) (bk_mg h' h5')) (hn X h4 (h5.trans fun x hx => mg_act hx))]

/-- **提出的常数与水平族无关。** -/
theorem dc_local (h : Levels L Om) (h' : Levels L Om') (h0 : x₀ ∈ act Om 0) (h0' : x₀ ∈ act Om' 0)
    (hy : yv L Om x₀ (i + 2) ∈ act Om (i + 2)) (hy' : yv L Om' x₀ (i + 2) ∈ act Om' (i + 2))
    (hw : ∀ Y, yv L Om x₀ i ∈ Y → Bk Om i Y → Bk Om' i Y → w Y = w' Y)
    (hn : ∀ Y, yv L Om x₀ i ∈ Y → Y ⊆ act Om i → F.Nice Y (w Y)) :
    B.dc Om x₀ i w = B.dc Om' x₀ i w' := by
  have hup : ∀ {Om : ℕ → Finset (Fin 3 → ℤ)}, Levels L Om → x₀ ∈ act Om 0 →
      yv L Om x₀ (i + 2) ∈ act Om (i + 2) →
      up (L := L) (up (L := L) (yv L Om x₀ i)) ∈ act Om (i + 2) := by
    intro Om h h0 hy
    obtain ⟨h1, h2⟩ := yv_up (i := i + 1) h h0 hy
    obtain ⟨h3, _⟩ := yv_up h h0 h2
    rw [← h3, ← h1]; exact hy
  have d1 := (yv_up (i := i + 1) h h0 hy).2
  have d1' := (yv_up (i := i + 1) h' h0' hy').2
  have e0 := yv_eq h h' h0 h0' i (yv_up h h0 d1).2 (yv_up h' h0' d1').2
  have hSg : ∀ {Om Om' : ℕ → Finset (Fin 3 → ℤ)}, Levels L Om' →
      up (L := L) (up (L := L) (yv L Om' x₀ i)) ∈ act Om' (i + 2) →
      yv L Om x₀ i = yv L Om' x₀ i → ∀ X ∈ Sg L Om x₀ i, X ∈ Sg L Om' x₀ i ∧
        X ⊆ mg L Om' i ∧ Bk Om' (i + 1) (X.image (up (L := L))) := by
    intro Om Om' h' hyy e0 X hX
    obtain ⟨h3, h4, h5, h6, h7⟩ := mem_filter.1 hX
    obtain ⟨h8, h9⟩ := small_deep h' (fun x hx => (mem_mg.1 (h5 hx)).1) h7 h6 (e0 ▸ h4) hyy
    exact ⟨mem_filter.2 ⟨mem_polys.2 ⟨fun x hx => mem_tl.2 (Or.inr (mg_act (h8 hx))), h7.1⟩,
      e0 ▸ h4, h8, h6, h7⟩, h8, h9⟩
  have s1 := hSg (Om := Om) (Om' := Om') h' (hup h' h0' hy') e0
  have s2 := hSg (Om := Om') (Om' := Om) h (hup h h0 hy) e0.symm
  rw [dc, dc]
  refine sum_congr (Subset.antisymm (fun X hX => (s1 X hX).1) fun X hX => (s2 X hX).1) fun X hX' => ?_
  have hX := (s2 X hX').1
  obtain ⟨h1, h2, h3⟩ := s1 X hX
  obtain ⟨_, h4, h5⟩ := s2 X h1
  have h6 := (mem_filter.1 hX).2.1
  exact aX_local h h' h5 h3 (hw X h6 (bk_mg h h4) (bk_mg h' h2)) (hn X h6 (h4.trans fun x hx => mg_act hx))

end Bulk

end

end Flow

end ConformalPhi4
