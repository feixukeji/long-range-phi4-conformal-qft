import ConformalPhi4.BMSEstimates

/-! A11 按细块重排抽取和。 -/

open Finset MeasureTheory

namespace ConformalPhi4.BMS

open Flow Tiling Cluster

open Classical in
theorem mem_sm_iff {L : ℕ} (hL : 0 < L) {l : Blk} {X : Finset Blk} :
    X ∈ sm L l ↔ IsPoly L l.lev X ∧ X.card ≤ 8 ∧ l ∈ X := by
  rw [sm, mem_filter, mem_SmA]
  constructor
  · rintro ⟨⟨hs, hc, hn⟩, hl⟩
    refine ⟨⟨hc, fun x hx => nb_lev (fun z hz => ?_) x (hs hx)⟩, hn, hl⟩
    rw [mem_singleton.1 hz]
  · rintro ⟨⟨hc, hlev⟩, hn, hl⟩
    exact ⟨⟨small_nb hL hlev hc hn hl (mem_singleton_self l), hc, hn⟩, hl⟩

open Classical in
theorem closure_in_sm {L : ℕ} (hL : Odd L) {l x : Blk} (hl : l.lev = 1)
    (hx : x ∈ kids L {l}) {X : Finset Blk} (hX : X ∈ sm L x) :
    X.image (up (L := L)) ∈ sm L l := by
  have hup : up (L := L) x = l := (Bulk.kids_one hL hl).1 hx
  have hxlev : x.lev = 0 := by
    have h := congrArg Blk.lev hup
    simp only [up, hl] at h
    omega
  obtain ⟨⟨hc, hlev⟩, hcard, hmem⟩ := (mem_sm_iff hL.pos).1 hX
  apply (mem_sm_iff hL.pos).2
  refine ⟨⟨Step.conn_image (fun a b hab => tch_mono (sub_up hL a) (sub_up hL b) hab) hc,
    ?_⟩, (card_image_le.trans hcard), hup ▸ mem_image_of_mem _ hmem⟩
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
  change a.lev + 1 = l.lev
  rw [hlev a ha, hxlev, hl]

open Classical in
/-- 将先按粗闭包求和的 A11 细块项改为先对细块求和。 -/
theorem sum_closed_extraction {L : ℕ} (hL : Odd L) {l : Blk} (hl : l.lev = 1)
    {M : Type*} [AddCommMonoid M] (a : Finset Blk → Blk → M) :
    ∑ W ∈ sm L l, ∑ X ∈ FSp.clos L W, ∑ x ∈ X.filter (fun x => up (L := L) x = l), a X x =
      ∑ x ∈ kids L {l}, ∑ X ∈ sm L x, a X x := by
  simp only [sum_sigma']
  refine sum_nbij'
    (fun (p : Σ _ : Finset Blk, Σ _ : Finset Blk, Blk) => ⟨p.2.2, p.2.1⟩)
    (fun (p : Σ _ : Blk, Finset Blk) => ⟨p.2.image (up (L := L)), p.2, p.1⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨W, X, x⟩ hp
    obtain ⟨_, hX, hx⟩ := by simpa only [mem_sigma] using hp
    obtain ⟨_, ⟨hconn, hlev⟩, hcard, _⟩ := mem_filter.1 hX
    obtain ⟨hxX, hxl⟩ := mem_filter.1 hx
    refine mem_sigma.2 ⟨(Bulk.kids_one hL hl).2 hxl,
      (mem_sm_iff hL.pos).2 ⟨⟨hconn, fun y hy => (hlev y hy).trans (hlev x hxX).symm⟩,
        hcard, hxX⟩⟩
  · rintro ⟨x, X⟩ hp
    obtain ⟨hx, hX⟩ := mem_sigma.1 hp
    have hxup := (Bulk.kids_one hL hl).1 hx
    have hW := closure_in_sm hL hl hx hX
    obtain ⟨⟨hconn, hlev⟩, hcard, hxX⟩ := (mem_sm_iff hL.pos).1 hX
    obtain ⟨⟨_, hWlev⟩, _, _⟩ := (mem_sm_iff hL.pos).1 hW
    have hxlev : x.lev = 0 := by
      have h := congrArg Blk.lev hxup
      simp only [up, hl] at h
      omega
    refine mem_sigma.2 ⟨hW, mem_sigma.2 ⟨mem_filter.2 ⟨mem_powerset.2 ?_,
      ⟨hconn, fun y hy => (hlev y hy).trans hxlev⟩, hcard, rfl⟩, mem_filter.2 ⟨hxX, hxup⟩⟩⟩
    intro y hy
    apply (mem_kids hL (i := 0) fun z hz => (hWlev z hz).trans hl).2
    exact mem_image_of_mem _ hy
  · rintro ⟨W, X, x⟩ hp
    obtain ⟨_, hX, _⟩ := by simpa only [mem_sigma] using hp
    exact congrArg (fun V => (⟨V, X, x⟩ : Σ _ : Finset Blk, Σ _ : Finset Blk, Blk))
      (mem_filter.1 hX).2.2.2
  · rintro ⟨x, X⟩ _
    rfl


private theorem cb_unique {a b : Blk} (hlev : a.lev = b.lev) {x : E3}
    (ha : x ∈ cb a) (hb : x ∈ cb b) : a = b := by
  classical
  by_contra hab
  have hpair : ∀ z ∈ ({a, b} : Finset Blk), z.lev = a.lev := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · rfl
    · rw [mem_singleton.1 hz, hlev]
  exact Set.disjoint_left.1 (FSp.cb_disj hpair (by simp) (by simp) hab) ha hb

open Classical in
private theorem connected_pair {L : ℕ} {a b : Blk} (hab : Tch L a b) :
    Conn (Tch L) {a, b} := by
  classical
  refine ⟨⟨a, by simp⟩, fun S hS hne hc => subset_antisymm hS ?_⟩
  obtain ⟨z, hz⟩ := hne
  have hz' : z = a ∨ z = b := by simpa using hS hz
  rcases hz' with hza | hzb
  · rw [hza] at hz
    have hb : b ∈ S := by
      by_contra hn
      exact hc a hz b (by simp) hn hab
    exact insert_subset_iff.2 ⟨hz, singleton_subset_iff.2 hb⟩
  · rw [hzb] at hz
    have ha : a ∈ S := by
      by_contra hn
      exact hc b hz a (by simp) hn (tch_symm hab)
    exact insert_subset_iff.2 ⟨ha, singleton_subset_iff.2 hz⟩

/-- A11: the point-pair sections at a block sum to the full kernel integral. -/
theorem sum_kernel_sections {L : ℕ} (hL : 0 < L) {l : Blk} {x : E3} (hx : x ∈ cb l)
    {k : E3 → ℝ} (hk : Integrable k) (hsupp : ∀ z, 1 ≤ ‖z‖ → k z = 0) :
    ∑ W ∈ sm L l, (∫ y in {y | (x, y) ∈ tX W}, k (x - y)) = ∫ z, k z := by
  classical
  let S (W : Finset Blk) := {y | (x, y) ∈ tX W}
  have hS (W : Finset Blk) : MeasurableSet (S W) :=
    (tX_meas W).preimage (measurable_const.prodMk measurable_id)
  have hshift : Integrable (fun y => k (x - y)) := (integrable_comp_sub_left k x).2 hk
  let f (W : Finset Blk) := (S W).indicator (fun y => k (x - y))
  have hf (W : Finset Blk) : (∫ y in S W, k (x - y)) = ∫ y, f W y :=
    (integral_indicator (hS W)).symm
  change (∑ W ∈ sm L l, (∫ y in S W, k (x - y))) = _
  simp_rw [hf]
  rw [← integral_finsetSum _ (fun W _ => hshift.indicator (hS W)),
    ← integral_sub_left_eq_self k volume x]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change (∑ W ∈ sm L l, f W y) = k (x - y)
  by_cases hxy : 1 ≤ ‖x - y‖
  · rw [hsupp (x - y) hxy]
    exact sum_eq_zero fun W _ => by simp [f, Set.indicator_apply, hsupp (x - y) hxy]
  let b : Blk := ⟨l.lev, fun i => ⌊y i + 1 / 2⌋⟩
  have hb : y ∈ cb b := by
    intro i
    have hlo := Int.floor_le (y i + 1 / 2)
    have hhi := Int.lt_floor_add_one (y i + 1 / 2)
    change ((⌊y i + 1 / 2⌋ : ℤ) : ℝ) - 1 / 2 ≤ y i ∧ y i < ((⌊y i + 1 / 2⌋ : ℤ) : ℝ) + 1 / 2
    constructor <;> linarith
  have ht : Tch L l b := by
    rw [show l = ⟨l.lev, l.pos⟩ from rfl, show b = ⟨l.lev, b.pos⟩ from rfl,
      tch_same hL]
    intro i
    have hd := (norm_le_pi_norm (x - y) i).trans_lt (lt_of_not_ge hxy)
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_lt] at hd
    have h₁ : (-2 : ℤ) < l.pos i - b.pos i := by exact_mod_cast (show
      (-2 : ℝ) < (l.pos i : ℝ) - (b.pos i : ℝ) by linarith [(hx i).2, (hb i).1, hd.1])
    have h₂ : l.pos i - b.pos i < (2 : ℤ) := by exact_mod_cast (show
      (l.pos i : ℝ) - (b.pos i : ℝ) < 2 by linarith [(hx i).1, (hb i).2, hd.2])
    exact abs_le.2 ⟨by omega, by omega⟩
  have hW : ({l, b} : Finset Blk) ∈ sm L l := by
    apply (mem_sm_iff hL).2
    refine ⟨⟨connected_pair ht, ?_⟩, card_le_two.trans (by decide), by simp⟩
    intro z hz
    rcases (show z = l ∨ z = b by simpa using hz) with rfl | rfl <;> rfl
  have hmem : y ∈ S {l, b} := ⟨l, by simp, b, by simp, hx, hb, fun z hz => by simpa using hz⟩
  rw [sum_eq_single_of_mem {l, b} hW, show f {l, b} y = k (x - y) from Set.indicator_of_mem hmem _]
  intro W hWs hne
  apply Set.indicator_of_notMem
  intro hy
  obtain ⟨a, ha, b', hb', hxa, hyb', hall⟩ := hy
  have hlev := ((mem_sm_iff hL).1 hWs).1.2
  have ea : a = l := cb_unique (hlev a ha) hxa hx
  have eb : b' = b := cb_unique (hlev b' hb') hyb' hb
  subst a
  subst b'
  exact hne (subset_antisymm (fun z hz => by simpa using hall z hz)
    (insert_subset_iff.2 ⟨ha, singleton_subset_iff.2 hb'⟩))


open Classical in
/-- An equivalence preserving contact on each level carries the small sets at a block
onto the small sets at its image. -/
theorem sm_image_equiv {L : ℕ} (hL : 0 < L) (e : Blk ≃ Blk)
    (hlev : ∀ x, (e x).lev = x.lev)
    (ht : ∀ x y, x.lev = y.lev → (Tch L (e x) (e y) ↔ Tch L x y)) (l : Blk) :
    (sm L l).image (fun X => X.image e) = sm L (e l) := by
  classical
  have hf (b : Blk ≃ Blk) (hb : ∀ x, (b x).lev = x.lev)
      (ht' : ∀ x y, x.lev = y.lev → (Tch L (b x) (b y) ↔ Tch L x y))
      {x : Blk} {X : Finset Blk} (hX : X ∈ sm L x) : X.image b ∈ sm L (b x) := by
    obtain ⟨⟨hc, hXlevel⟩, hcard, hmem⟩ := (mem_sm_iff hL).1 hX
    let r (x y : Blk) := x.lev = y.lev ∧ Tch L x y
    have hr : Conn r X := ActBound.conn_congr (fun y hy z hz _ h =>
      ⟨(hXlevel y hy).trans (hXlevel z hz).symm, h⟩) hc
    have hcr := Step.conn_image (q := b) (fun y z (h : r y z) =>
      show r (b y) (b z) from ⟨by rw [hb, hb]; exact h.1, (ht' y z h.1).2 h.2⟩) hr
    have hc' : Conn (Tch L) (X.image b) := ActBound.conn_congr (fun _ _ _ _ _ (h : r _ _) => h.2) hcr
    refine (mem_sm_iff hL).2 ⟨⟨hc', ?_⟩, card_image_le.trans hcard, mem_image_of_mem b hmem⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    simpa only [hb] using hXlevel y hy
  apply subset_antisymm
  · intro X hX
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hX
    exact hf e hlev ht hY
  · intro X hX
    have hs (x : Blk) : (e.symm x).lev = x.lev := by simpa using (hlev (e.symm x)).symm
    have hsT (x y : Blk) (hxy : x.lev = y.lev) :
        Tch L (e.symm x) (e.symm y) ↔ Tch L x y := by
      simpa using (ht (e.symm x) (e.symm y) (by simpa only [hs])).symm
    refine mem_image.2 ⟨X.image e.symm, ?_, by simp [image_image, Function.comp_def]⟩
    simpa using hf e.symm hs hsT hX

/-- Integer translations preserve level labels. -/
def blockTranslation (a : Fin 3 → ℤ) : Blk ≃ Blk where
  toFun := translateBlock a
  invFun := translateBlock (-a)
  left_inv x := by ext <;> simp [translateBlock, add_assoc]
  right_inv x := by ext <;> simp [translateBlock, add_assoc]

/-- Coordinate reflection on lattice blocks, used to pair the mixed coefficients. -/
def blockReflection (i : Fin 3) : Blk ≃ Blk where
  toFun := reflectBlock i
  invFun := reflectBlock i
  left_inv x := by
    ext j
    · rfl
    · by_cases h : j = i <;> simp [reflectBlock, h]
  right_inv x := by
    ext j
    · rfl
    · by_cases h : j = i <;> simp [reflectBlock, h]

open Classical in
theorem sm_translate {L : ℕ} (hL : 0 < L) (a : Fin 3 → ℤ) (l : Blk) :
    (sm L l).image (fun X => X.image (translateBlock a)) = sm L (translateBlock a l) := by
  apply sm_image_equiv hL (blockTranslation a) (fun _ => rfl) _ l
  rintro ⟨j, x⟩ ⟨j', y⟩ h
  change j = j' at h
  subst j'
  change Tch L ⟨j, x + a⟩ ⟨j, y + a⟩ ↔ Tch L ⟨j, x⟩ ⟨j, y⟩
  simp only [tch_same hL, Lattice.Touch, Pi.add_apply, add_sub_add_right_eq_sub]

open Classical in
theorem sm_reflect {L : ℕ} (hL : 0 < L) (i : Fin 3) (l : Blk) :
    (sm L l).image (fun X => X.image (reflectBlock i)) = sm L (reflectBlock i l) := by
  apply sm_image_equiv hL (blockReflection i) (fun _ => rfl) _ l
  rintro ⟨j, x⟩ ⟨j', y⟩ h
  change j = j' at h
  subst j'
  change Tch L ⟨j, fun k => if k = i then -x k else x k⟩
    ⟨j, fun k => if k = i then -y k else y k⟩ ↔ Tch L ⟨j, x⟩ ⟨j, y⟩
  simp only [tch_same hL, Lattice.Touch]
  refine forall_congr' fun k => ?_
  by_cases hk : k = i
  · rw [if_pos hk, if_pos hk, neg_sub_neg, abs_sub_comm]
  · simp [hk]

end ConformalPhi4.BMS
