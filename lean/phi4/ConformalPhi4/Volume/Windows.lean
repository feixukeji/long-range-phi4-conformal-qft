import ConformalPhi4.Volume.Boundary

/-! Centered windows and distance to their exterior. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling GasLog Cluster ConformalPhi4.Lattice Classical

def window (r : ℕ) := (box 0 r).image (block 0)

variable {a r s d L : ℕ} {X Λ : Finset Blk}

lemma window_iff {x : Blk} : x ∈ window r ↔ x.lev = 0 ∧ ∀ i, |x.pos i| ≤ (r:ℤ) := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨rfl,fun i => by simpa [block] using mem_box.mp hy i⟩
  rintro ⟨hl,h⟩
  exact mem_image.mpr ⟨x.pos,mem_box.mpr (fun i => by simpa using h i),Blk.ext hl.symm rfl⟩

lemma window_lev (r : ℕ) : ∀ x ∈ window r, x.lev = 0 := fun _ hx => (window_iff.mp hx).1

theorem window_eventually (hx : ∀ x ∈ X, x.lev = 0) : ∀ᶠ r in atTop, X ⊆ window r := by
  simp only [Finset.subset_iff]
  refine (eventually_all_finset X).mpr fun x h => ?_
  have hh : ∀ᶠ r : ℕ in atTop, ∀ i, |x.pos i| ≤ (r:ℤ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  exact hh.mono fun _ h' => window_iff.mpr ⟨hx _ h,h'⟩

lemma window_mono (h : r ≤ s) : window r ⊆ window s := by
  intro x hx
  obtain ⟨hl,hm⟩ := window_iff.mp hx
  exact window_iff.mpr ⟨hl,fun i => (hm i).trans (by exact_mod_cast h)⟩

lemma same_touch (hL : 0 < L) {x y : Blk} (hx : x.lev = 0) (hy : y.lev = 0) :
    Tch L x y ↔ Touch x.pos y.pos := by
  convert tch_same hL 0 x.pos y.pos using 1
  rw [show (⟨0,x.pos⟩:Blk) = x from Blk.ext hx.symm rfl,show (⟨0,y.pos⟩:Blk) = y from Blk.ext hy.symm rfl]

theorem window_buffer (hL : 0 < L) (hl : ∀ x ∈ Λ, x.lev = 0)
    (hx : X ⊆ window r) (hs : r+d+1 ≤ s) : Buffered (Tch L) Λ (window s) X d := by
  intro Z hz
  obtain ⟨hm,ha,hb⟩ := mem_filter.mp hz
  obtain ⟨hu,hc⟩ := mem_filter.mp hm
  have hp : IsPoly L 0 Z := ⟨hc,fun z h => hl z (mem_powerset.mp hu h)⟩
  obtain ⟨u,hu',huZ⟩ := not_disjoint_iff.mp ha
  obtain ⟨v,hv,hvZ⟩ := not_disjoint_iff.mp hb
  obtain ⟨_,x,hx',ht⟩ := mem_filter.mp hu'
  have hw := window_iff.mp (hx hx')
  have he := (same_touch hL hw.1 (hp.2 u huZ)).mp ht
  by_contra! hn
  refine (mem_sdiff.mp hv).2 (window_iff.mpr ⟨hp.2 v hvZ,fun i => ?_⟩)
  have hd : |u.pos i - v.pos i| ≤ 2 * (Z.card:ℤ) := by
    exact_mod_cast polymer_diameter hL hp huZ hvZ i
  have h₁ := abs_le.mp (he i)
  have h₂ := abs_le.mp (hw.2 i)
  rw [abs_le] at hd ⊢
  omega

lemma project_chart (a r : ℕ) : project a (window r) = chart a r := by
  rw [project,window,image_image]
  unfold chart; congr!

lemma projection_subset (a : ℕ) {Y : Finset Blk} (hs : X ⊆ Y) :
    project a X ⊆ project a Y := image_subset_image hs


lemma chart_section (ha : 2*r+2 ≤ a) (hx : X ⊆ window r) :
    (project a X).image (block 0 ∘ unchart a r) = X := by
  unfold project
  rw [image_image]
  refine (image_congr (g := id) fun x hi => ?_).trans image_id
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hx hi)
  exact congrArg (block 0) (unchart_eq ha hb)

lemma project_witness {i : Site a} (hi : i ∈ project a X) : ∃ x ∈ X, reduce a x.pos = i := mem_image.mp hi

local instance (priority := high) winEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem chart_buffer [NeZero a] (hx : X ⊆ window r) (hs : r+d+1 ≤ s) (ha : 2*s+2 ≤ a) :
    Buffered Adj univ (chart a s) (project a X) d := by
  intro Z hz
  obtain ⟨hm,hu,hv⟩ := mem_filter.mp hz
  obtain ⟨_,hc⟩ := mem_filter.mp hm
  obtain ⟨u,hu',huZ⟩ := not_disjoint_iff.mp hu
  obtain ⟨v,hv',hvZ⟩ := not_disjoint_iff.mp hv
  obtain ⟨_,x,hx',ht⟩ := mem_filter.mp hu'
  obtain ⟨b,hb,rfl⟩ := project_witness hx'
  obtain ⟨z,hz',ht'⟩ := edge_lift ht
  have hw := window_iff.mp (hx hb)
  by_contra! hn
  have hmz : reduce a z ∈ Z := hz'.symm ▸ huZ
  obtain ⟨f,hf,_,hfe⟩ := lift_root hmz (by omega)
  refine (mem_sdiff.mp hv').2 (mem_image.mpr ⟨f v,mem_box.mpr ?_,hf.sectionOn _ hvZ⟩)
  intro i
  have hp := hf.polymer hc (by decide : 0 < 1) 0
  have ht₀ := polymer_diameter (by decide : 0 < 1) hp
    (mem_image_of_mem _ hmz) (mem_image_of_mem _ hvZ) i
  have hd : |f (reduce a z) i - f v i| ≤ 2 * ((Z.image (block 0 ∘ f)).card:ℤ) := by
    exact_mod_cast ht₀
  have hj : (Z.image (block 0 ∘ f)).card ≤ Z.card := card_image_le
  have h₁ := abs_le.mp (ht' i)
  have h₂ := abs_le.mp (hw.2 i)
  rw [hfe,abs_le] at hd
  rw [Pi.zero_apply,abs_le]
  omega

end
end ConformalPhi4.Volume
