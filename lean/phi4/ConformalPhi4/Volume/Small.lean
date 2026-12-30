import ConformalPhi4.Volume.Patch
import ConformalPhi4.BMSExtractionGeometry

/-! All small supports at a root, including the ones extending beyond the
prescribed output. This is needed for both the vacuum and the new weight. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Tiling Cluster BMS Classical

variable {a L : ℕ} {l : Blk} {Y : Finset Blk}
def residue (a : ℕ) (x : Blk) := reduce a x.pos

lemma projected_conn (hL : 1 ≤ L) {i : ℕ} (hy : IsPoly L i Y) :
    Conn Adj (project a Y) := by
  have ht : ∀ x ∈ Y, ∀ y ∈ Y, Tch L x y → Adj (residue a x) (residue a y) := by
    intro x hx y hy' hxy
    have he (x) (hx : x ∈ Y) : x = ⟨i,x.pos⟩ := Blk.ext (hy.2 x hx) rfl
    rw [he x hx,he y hy'] at hxy
    exact adj_reduce ((tch_same hL i _ _).mp hxy)
  have h := conn_map hy.1 (residue a) (S := Adj) ht
  unfold project
  unfold residue at h
  convert h using 1
  congr!

lemma small_near_root (hL : 1 ≤ L) (hy : Y ∈ sm L l) {x : Blk} (hx : x ∈ Y) (i) :
    |x.pos i - l.pos i| ≤ 14 := by
  obtain ⟨hp,hn,hl⟩ := (mem_sm_iff hL).mp hy
  exact small_near hL hp.1 hn hp.2 hl hx i

theorem project_inj_small (ha : 29 ≤ a) (hL : 1 ≤ L) (l : Blk) :
    Set.InjOn (project a) (sm L l) := by
  have hsub (Y W : Finset Blk) (hy : Y ∈ sm L l) (hw : W ∈ sm L l)
      (he : project a Y = project a W) : Y ⊆ W := by
    intro x hx
    have hm : residue a x ∈ project a W := he ▸ mem_image_of_mem _ hx
    obtain ⟨y,hy',hxy⟩ := mem_image.mp hm
    have eq : y = x := by
      refine Blk.ext ((((mem_sm_iff hL).mp hw).1.2 y hy').trans
        (((mem_sm_iff hL).mp hy).1.2 x hx).symm) ?_
      funext i
      apply eq_of_close (a := a) (congrFun hxy i)
      have h₁ := abs_le.mp (small_near_root hL hy hx i)
      have h₂ := abs_le.mp (small_near_root hL hw hy' i)
      rw [abs_lt]; omega
    exact eq ▸ hy'
  intro U hu V hv e
  exact Subset.antisymm (hsub U V hu hv e) (hsub V U hv hu e.symm)

theorem project_small [NeZero a] (ha : 9 ≤ a) (hL : 1 ≤ L) (l : Blk) :
    (sm L l).image (project a) = (small a).filter (fun W => residue a l ∈ W) := by
  ext X
  simp only [mem_image,small,mem_filter,mem_powerset,subset_univ,true_and]
  constructor
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨hp,hn,hl⟩ := (mem_sm_iff hL).mp hY
    exact ⟨⟨projected_conn hL hp,card_image_le.trans hn⟩,mem_image_of_mem _ hl⟩
  rintro ⟨⟨hc,hn⟩,hl⟩
  have ht : X.card < a := by omega
  have hb : reduce a l.pos ∈ X := hl
  obtain ⟨h,_,he⟩ := rooted_spec hb ht
  refine ⟨lifted l.lev l.pos X,(mem_sm_iff hL).mpr ?_,project_lifted hb ht _⟩
  exact ⟨h.polymer hc hL _,(lifted_card hb ht _).trans_le hn,
    mem_image.mpr ⟨_,hb,Blk.ext rfl he⟩⟩

lemma filter_small {Z : Finset Blk} (hL : 1 ≤ L)
    (hZ : ∀ z ∈ Z, z.lev = 1) (hl : l ∈ Z) :
    (SmA L (nb Z)).filter (fun W => l ∈ W) = sm L l := by
  ext W
  rw [mem_filter,mem_SmA,mem_sm_iff hL]
  constructor
  · rintro ⟨⟨hw,hc,hn⟩,hm⟩
    exact ⟨⟨hc,fun z hz => (nb_lev hZ z (hw hz)).trans (hZ l hl).symm⟩,hn,hm⟩
  rintro ⟨⟨hc,hw⟩,hn,hm⟩
  exact ⟨⟨small_nb hL hw hc hn hm hl,hc,hn⟩,hm⟩

theorem small_prod [NeZero a] (ha : 29 ≤ a) (hL : 1 ≤ L) (l : Blk)
    {R : Type*} [CommMonoid R] (F : Finset (Site a) → R) :
    (∏ Y ∈ sm L l, F (project a Y)) =
      ∏ Y ∈ (small a).filter (fun W => residue a l ∈ W), F Y := by
  rw [← project_small (by omega : 9 ≤ a) hL,prod_image (project_inj_small ha hL l)]

end
end ConformalPhi4.Volume
