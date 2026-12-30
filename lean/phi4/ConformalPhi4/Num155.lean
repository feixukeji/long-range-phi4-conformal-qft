/-
命题 15.5 证明中的 (I2)：可变尺度的归纳估计，数值部分。

权 `𝖠_i(Y) = M₁^{2 |Y_a| + |Y_f|}`（文稿的 `𝖬 = M₁²`）。不含于 `Ω_{i+1}` 的活动度由 `Gain.gain` 得因子
`θ = B^217 / M₁`，`B = e⁴ C`；`M₁` 可依赖 `L`，所以取 `θ` 小到能抵消 `L`-块内的求和。
含于 `Ω_{i+1}` 的活动度是体的，用引理 15.6。
-/
import ConformalPhi4.Tiling

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Tiling

open Step ConformalPhi4.Lattice Cluster Extraction ActBound

open Classical in
section

variable {L : ℕ} {Om : ℕ → Finset (Fin 3 → ℤ)}

/-- `𝖠_i` 的块权。 -/
noncomputable def γl (Om : ℕ → Finset (Fin 3 → ℤ)) (M₁ : ℝ) (i : ℕ) (x : Blk) : ℝ :=
  if x ∈ act Om i then M₁ ^ 2 else M₁

lemma one_le_γl {M₁ : ℝ} (hM : 1 ≤ M₁) (i : ℕ) (x : Blk) : 1 ≤ γl Om M₁ i x := by
  unfold γl; split_ifs
  · exact one_le_pow₀ hM
  · exact hM

lemma fz_act {i : ℕ} {x : Blk} (hx : x ∈ fz L Om i) : x ∉ act Om i := fun h => by
  have h1 := (mem_fz.1 hx).1
  have h2 := (mem_act.1 h).1
  omega

lemma mg_act {i : ℕ} {x : Blk} (hx : x ∈ mg L Om i) : x ∈ act Om i :=
  mem_act.2 ⟨(mem_mg.1 hx).1, (mem_mg.1 hx).2.1⟩

lemma act_succ {i : ℕ} {x : Blk} (hx : x ∈ act Om i) : x ∉ act Om (i + 1) := fun h => by
  have h1 := (mem_act.1 hx).1
  have h2 := (mem_act.1 h).1
  omega

lemma fz_act_succ {i : ℕ} {x : Blk} (hx : x ∈ fz L Om i) : x ∉ act Om (i + 1) := fun h => by
  have h1 := (mem_fz.1 hx).1
  have h2 := (mem_act.1 h).1
  omega

lemma gw_const {γ : Blk → ℝ} {c : ℝ} {X : Finset Blk} (h : ∀ x ∈ X, γ x = c) :
    gw γ X = c ^ X.card := by
  rw [gw, prod_congr rfl h, prod_const]

/-- 同一层的连通集取闭包。 -/
lemma clos_up (hodd : Odd L) (hL : 180 ≤ L) {i : ℕ} {C : Finset Blk} (hlev : ∀ x ∈ C, x.lev = i)
    (hc : Conn (Tch L) C) (h9 : 9 ≤ C.card) :
    9 * (C.image (up (L := L))).card ≤ 8 * C.card := by
  have hinj : Set.InjOn Blk.pos (C : Set Blk) := fun x hx y hy he =>
    Blk.ext ((hlev x hx).trans (hlev y hy).symm) he
  have h1 : (C.image Blk.pos).card = C.card := card_image_of_injOn hinj
  have h2 : Conn Touch (C.image Blk.pos) := by
    refine ⟨hc.1.image _, fun 𝒜 h𝒜 hne hcl => ?_⟩
    have h3 := hc.2 (C.filter fun x => x.pos ∈ 𝒜) (filter_subset _ _) ?_ ?_
    · refine h𝒜.antisymm fun a ha => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      rw [← h3] at hx
      exact (mem_filter.1 hx).2
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (h𝒜 ha)
      exact ⟨x, mem_filter.2 ⟨hx, ha⟩⟩
    · intro x hx y hy hyn hxy
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      refine hcl x.pos hx2 y.pos (mem_image_of_mem _ hy) (fun hy2 => hyn (mem_filter.2 ⟨hy, hy2⟩)) ?_
      have h4 : x = ⟨i, x.pos⟩ := Blk.ext (hlev x hx1) rfl
      have h5 : y = ⟨i, y.pos⟩ := Blk.ext (hlev y hy) rfl
      rw [h4, h5] at hxy
      exact (tch_same hodd.pos i _ _).1 hxy
  have h3 := card_closure_le hL h2 (by rw [h1]; exact h9)
  have h4 : (C.image (up (L := L))).card ≤ ((C.image Blk.pos).image (par L)).card := by
    have h5 : C.image (up (L := L)) ⊆ ((C.image Blk.pos).image (par L)).image (Blk.mk (i + 1)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      refine mem_image.2 ⟨par L x.pos, mem_image_of_mem _ (mem_image_of_mem _ hx), ?_⟩
      exact Blk.ext (by simp [up, hlev x hx]) rfl
    exact (card_le_card h5).trans card_image_le
  rw [h1] at h3
  have h6 : ((C.image Blk.pos).image (par L)).card = (@Finset.image _ _
    (fun a b => Fintype.decidablePiFintype a b) (par L) (C.image Blk.pos)).card := by congr!
  rw [h6] at h4
  have h7 : (C.image Blk.pos) = (@Finset.image _ _
    (fun a b => Fintype.decidablePiFintype a b) Blk.pos C) := by congr!
  omega

/-- 含于 `mg` 的连通集取闭包。 -/
lemma clos_mg (h : Levels L Om) (i : ℕ) {C : Finset Blk} (hC : C ⊆ mg L Om i) (hc : Conn (Tch L) C)
    (h9 : 9 ≤ C.card) : 9 * (C.image (cls L Om i)).card ≤ 8 * C.card := by
  have h1 : C.image (cls L Om i) = C.image (up (L := L)) :=
    image_congr fun x hx => cls_mg (hC hx)
  rw [h1]
  exact clos_up h.odd h.large (fun x hx => (mem_mg.1 (hC hx)).1) hc h9

/-- `x` 在层 `i` 接触的 `mg` 块至多 27 个。 -/
lemma deg_mg (h : Levels L Om) (i : ℕ) {e : Blk} (he : e.lev = i) :
    ((mg L Om i).filter (Tch L e)).card ≤ 27 := by
  have h1 : (mg L Om i).filter (Tch L e) ⊆ (box e.pos 1).image (Blk.mk i) := by
    intro y hy
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    have h4 := (mem_mg.1 h2).1
    have h5 : e = ⟨i, e.pos⟩ := Blk.ext he rfl
    have h6 : y = ⟨i, y.pos⟩ := Blk.ext h4 rfl
    rw [h5, h6] at h3
    have h7 := (tch_same h.odd.pos i _ _).1 h3
    rw [h6]
    refine mem_image_of_mem _ (mem_box.2 fun k => ?_)
    rw [abs_sub_comm]; exact_mod_cast h7 k
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_box]; norm_num

/-- **(15.12)**，单个活动度的权。 -/
theorem weight_gain (h : Levels L Om) (i : ℕ) {X : Finset Blk} (hX : X ⊆ tl L Om i)
    (hc : Conn (Tch L) X) (hXU : ¬ X ⊆ mg L Om i) {M₁ C : ℝ} (hC : 1 ≤ C)
    (hM : (Real.exp 4 * C) ^ 217 ≤ M₁) (hne : (X \ fz L Om i).Nonempty) :
    M₁ * (gw (γe (fz L Om i) (γl Om M₁ (i + 1)) 4) (X.image (cls L Om i)) *
      C ^ (X \ fz L Om i).card) ≤ (Real.exp 4 * C) ^ 217 * gw (γl Om M₁ i) X := by
  set F := fz L Om i with hF
  set U := mg L Om i with hU
  set q := cls L Om i with hq
  set E := act Om i \ U with hE
  set B := Real.exp 4 * C with hB
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hB1 : 1 ≤ B := by nlinarith
  have hM1 : 1 ≤ M₁ := (one_le_pow₀ hB1).trans hM
  have hM0 : 0 < M₁ := by linarith
  have h1 := one_le_γl (Om := Om) hM1
  have h1' := one_le_γe (Fz := F) (h1 (i + 1)) (by norm_num : (0:ℝ) ≤ 4)
  -- 各部分
  have hpart : ∀ x ∈ X, x ∈ U ∨ x ∈ E ∨ x ∈ F := by
    intro x hx
    rcases mem_tl.1 (hX hx) with h2 | h2
    · exact Or.inr (Or.inr h2)
    · by_cases h3 : x ∈ U
      · exact Or.inl h3
      · exact Or.inr (Or.inl (mem_sdiff.2 ⟨h2, h3⟩))
  have hEact : ∀ x ∈ E, x ∈ act Om i := fun x hx => (mem_sdiff.1 hx).1
  have hEF : ∀ x ∈ E, x ∉ F := fun x hx hxF => fz_act hxF (hEact x hx)
  have hUF : ∀ x ∈ U, x ∉ F := fun x hx hxF => fz_act hxF (mg_act hx)
  -- 增益
  have hg := gain (T := Tch L) (q := q) (fun _ _ => tch_symm) (U := U) (E := E) hc hXU
    (fun x hx hxU hxE y hy hyU ht => by
      have hxF := ((hpart x hx).resolve_left hxU).resolve_left hxE
      have h2 : q y ∈ act Om (i + 1) := by
        have := image_mg h i
        rw [← this]; exact mem_image_of_mem _ hyU
      exact not_tch_fz h hxF h2 (tch_mono (sub_refl x) (sub_cls h i y) (tch_symm ht)))
    (fun e he => deg_mg h i (mem_act.1 (hEact e he)).1)
    (fun C hC hc' h9 => clos_mg h i hC hc' h9)
  set u := (X ∩ U).card with hu
  set e := (X ∩ E).card with he
  set f := (X ∩ F).card with hf
  set u' := ((X ∩ U).image q).card with hu'
  have huu : u' ≤ u := card_image_le
  have hn : (X \ F).card = u + e := by
    rw [hu, he, ← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_sdiff, mem_union, mem_inter]
      constructor
      · rintro ⟨hx, hxF⟩
        rcases hpart x hx with h2 | h2 | h2
        · exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨hx, h2⟩
        · exact absurd h2 hxF
      · rintro (⟨hx, h2⟩ | ⟨hx, h2⟩)
        · exact ⟨hx, hUF x h2⟩
        · exact ⟨hx, hEF x h2⟩
    · exact disjoint_left.2 fun x hx hx' =>
        (mem_sdiff.1 (mem_inter.1 hx').2).2 (mem_inter.1 hx).2
  have hn1 : 1 ≤ u + e := by rw [← hn]; exact card_pos.2 hne
  -- 新权
  have hnew : gw (γe F (γl Om M₁ (i + 1)) 4) (X.image q) ≤
      (M₁ ^ 2 * Real.exp 4) ^ u' * ((M₁ * Real.exp 4) ^ e * M₁ ^ f) := by
    have h2 : X.image q ⊆ (X ∩ U).image q ∪ ((X ∩ E) ∪ (X ∩ F)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rcases hpart x hx with h3 | h3 | h3
      · exact mem_union_left _ (mem_image_of_mem _ (mem_inter.2 ⟨hx, h3⟩))
      · have : q x = x := cls_not_mg (hX hx) (mem_sdiff.1 h3).2
        rw [this]
        exact mem_union_right _ (mem_union_left _ (mem_inter.2 ⟨hx, h3⟩))
      · have : q x = x := cls_not_mg (hX hx) fun h4 => hUF x h4 h3
        rw [this]
        exact mem_union_right _ (mem_union_right _ (mem_inter.2 ⟨hx, h3⟩))
    have h3 : gw (γe F (γl Om M₁ (i + 1)) 4) (X.image q) ≤
        gw (γe F (γl Om M₁ (i + 1)) 4) ((X ∩ U).image q ∪ ((X ∩ E) ∪ (X ∩ F))) := by
      rw [gw, gw, ← prod_sdiff h2]
      refine le_mul_of_one_le_left (gw_nonneg h1' _) (one_le_gw h1' _)
    refine h3.trans ((gw_union_le h1' _ _).trans ?_)
    refine mul_le_mul (le_of_eq ?_) ((gw_union_le h1' _ _).trans (le_of_eq ?_)) (gw_nonneg h1' _)
      (by positivity)
    · refine gw_const fun y hy => ?_
      have hy1 : y ∈ act Om (i + 1) := by
        have := image_mg h i
        rw [← this]; exact image_subset_image inter_subset_right hy
      rw [γe, if_neg fun h4 => fz_act_succ h4 hy1, γl, if_pos hy1]
    · congr 1
      · refine gw_const fun y hy => ?_
        have hyE := (mem_inter.1 hy).2
        rw [γe, if_neg (hEF y hyE), γl, if_neg (act_succ (hEact y hyE))]
      · refine gw_const fun y hy => ?_
        have hyF := (mem_inter.1 hy).2
        rw [γe, if_pos hyF, γl, if_neg (fz_act_succ hyF)]
  -- 旧权
  have hold : gw (γl Om M₁ i) X = (M₁ ^ 2) ^ (u + e) * M₁ ^ f := by
    have h2 : gw (γl Om M₁ i) X = gw (γl Om M₁ i) (X \ F) * gw (γl Om M₁ i) (X ∩ F) := by
      rw [gw, gw, gw, ← prod_union (disjoint_sdiff_inter X F), sdiff_union_inter]
    rw [h2]
    congr 1
    · rw [← hn]
      refine gw_const fun y hy => ?_
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hy
      rw [γl, if_pos]
      rcases hpart y h3 with h5 | h5 | h5
      · exact mg_act h5
      · exact hEact y h5
      · exact absurd h5 h4
    · refine gw_const fun y hy => ?_
      rw [γl, if_neg (fz_act (mem_inter.1 hy).2)]
  rw [hold, hn]
  -- 指数比较
  obtain ⟨d, hd⟩ : ∃ d, e + 2 * u = 2 * u' + (d + 1) := ⟨e + 2 * u - 2 * u' - 1, by omega⟩
  have hexp : u + e ≤ 217 * (d + 1) := by omega
  calc M₁ * (gw (γe F (γl Om M₁ (i + 1)) 4) (X.image q) * C ^ (u + e))
      ≤ M₁ * ((M₁ ^ 2 * Real.exp 4) ^ u' * ((M₁ * Real.exp 4) ^ e * M₁ ^ f) * C ^ (u + e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnew (by positivity)) hM0.le
    _ = (M₁ ^ (2 * u') * M₁ ^ e * M₁) * M₁ ^ f * (Real.exp 4 ^ (u' + e) * C ^ (u + e)) := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add (Real.exp 4)]; ring
    _ ≤ (M₁ ^ (2 * u') * M₁ ^ e * M₁) * M₁ ^ f * (B ^ 217 * M₁ ^ d) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc Real.exp 4 ^ (u' + e) * C ^ (u + e) ≤ Real.exp 4 ^ (u + e) * C ^ (u + e) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he4 (by omega)) (by positivity)
          _ = B ^ (u + e) := by rw [hB, mul_pow]
          _ ≤ B ^ (217 * (d + 1)) := pow_le_pow_right₀ hB1 hexp
          _ = (B ^ 217) ^ d * B ^ 217 := by rw [pow_mul, pow_succ]
          _ ≤ M₁ ^ d * B ^ 217 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM _) (by positivity)
          _ = _ := mul_comm _ _
    _ = B ^ 217 * (M₁ ^ (2 * u' + (d + 1) + e) * M₁ ^ f) := by
        rw [pow_add, pow_add, pow_succ]; ring
    _ = _ := by
        rw [← hd, ← pow_mul]; congr 3; ring

end

end Tiling

end ConformalPhi4
