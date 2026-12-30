import ConformalPhi4.UV.Marked.Base
import ConformalPhi4.WardLayerLimit

/-! 混合铺砌先投影到当前层。小连通集只要碰到锚区，
在足够大的盒子里便不含冻结块。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical GasLog BMS.Layers
attribute [local irreducible] Dg
variable {L n r s j d : ℕ} {X Y : Finset Blk} {Ω : ℕ → Finset Pos}
  {x y : Blk}

def parentAt (L n : ℕ) (x : Blk) := (up (L := L))^[n-x.lev] x

lemma parent_level (h : Levels L Ω) (hx : x ∈ tl L Ω n) : (parentAt L n x).lev = n := by
  rw [parentAt,(iter_up h x _).1]
  have hh : x.lev ≤ n := (mem_tl.mp hx).elim (fun a => (mem_fz.mp a).1.le)
    (fun a => (mem_act.mp a).1.le)
  omega

lemma parent_self (hx : x.lev = n) : parentAt L n x = x := by simp [parentAt,hx]

lemma parent_inside (h : Levels L Ω) (hx : x ∈ tl L Ω n)
    (hp : parentAt L n x ∈ act Ω n) : parentAt L n x = x := by
  rcases mem_tl.mp hx with hx|hx
  · obtain ⟨hl,_,hn⟩ := mem_fz.mp hx
    obtain ⟨d,hd⟩ : ∃ d, n-x.lev = d+1 := ⟨n-x.lev-1,by omega⟩
    have hh := (mem_act.mp hp).2
    rw [parentAt,hd] at hh
    exact (hn (descend h x d (by rwa [show x.lev+(d+1)=n by omega]))).elim
  exact parent_self (mem_act.mp hx).1

lemma parent_touch (h : Levels L Ω) (hx : x ∈ tl L Ω n) (hy : y ∈ tl L Ω n) (ht : Tch L x y) :
    Touch (parentAt L n x).pos (parentAt L n y).pos := by
  have hh : Tch L (parentAt L n x) (parentAt L n y) :=
    tch_mono (iter_up h x _).2 (iter_up h y _).2 ht
  have he (a) (ha : a ∈ tl L Ω n) :
      parentAt L n a = ⟨n,(parentAt L n a).pos⟩ := Blk.ext (parent_level h ha) rfl
  rw [he x hx,he y hy] at hh
  exact (tch_same h.odd.pos _ _ _).mp hh

lemma parent_diam (h : Levels L Ω) (hX : X ⊆ tl L Ω n) (hc : Conn (Tch L) X)
    (hx : x ∈ X) (hy : y ∈ X) (k : Fin 3) :
    |(parentAt L n x).pos k - (parentAt L n y).pos k| ≤ 2*(X.card:ℤ) := by
  obtain ⟨l,h₁,h₂,h₃⟩ := Walk.exists_walk (T := Tch L) (fun _ _ => tch_symm) hc
  let p := fun x => (parentAt L n x).pos
  have hh : (l.map p).IsChain Touch := by
    rw [List.isChain_map]
    exact h₁.imp_of_mem_imp fun a b ha hb hab =>
      parent_touch h (hX ((h₂ _).mp ha)) (hX ((h₂ _).mp hb)) hab
  have hd := chain_near _ hh (p x) (List.mem_map_of_mem ((h₂ _).mpr hx)) (p y)
    (List.mem_map_of_mem ((h₂ _).mpr hy)) k
  rw [List.length_map] at hd
  exact hd.trans (by omega)

lemma anchor_mono (h : r ≤ s) : anchor n r ⊆ anchor n s := by
  intro a ha
  obtain ⟨hl,hb⟩ := mem_anchor.mp ha
  exact mem_anchor.mpr ⟨hl,fun k => (hb k).trans (by exact_mod_cast h)⟩

lemma in_window (h : Levels L Ω) (ha : anchor n s ⊆ act Ω n)
    (hx : x ∈ tl L Ω n) (hp : ∀ k, |(parentAt L n x).pos k| ≤ (s:ℤ)) :
    x ∈ anchor n s := by
  have hm := mem_anchor.mpr ⟨parent_level h hx,hp⟩
  rwa [parent_inside h hx (ha hm)] at hm

lemma near_anchor (h : Levels L Ω) (ha : anchor n s ⊆ act Ω n)
    (hX : X ⊆ tl L Ω n) (hc : Conn (Tch L) X) (hx : x ∈ X)
    (hn : x ∈ anchor n r) (hs : r+2*X.card ≤ s) : X ⊆ anchor n s := by
  intro y hy
  refine in_window h ha (hX hy) fun k => ?_
  obtain ⟨hl,hb⟩ := mem_anchor.mp hn
  have hd := parent_diam h hX hc hx hy k
  rw [parent_self hl] at hd
  have ht := hb k
  rw [abs_le] at hd ht ⊢
  omega

lemma buffer (h : Levels L Ω) (ha : anchor n s ⊆ act Ω n) (hx : X ⊆ anchor n r)
    (hs : r+2*d+1 ≤ s)
    (hy : Y ∈ bridges (Tch L) (tl L Ω n) (nbr (Tch L) (tl L Ω n) X)
      (tl L Ω n \ anchor n s)) : d ≤ Y.card := by
  obtain ⟨hm,hu,hv⟩ := mem_filter.mp hy
  obtain ⟨ht,hc⟩ := mem_filter.mp hm
  have hY := mem_powerset.mp ht
  obtain ⟨a,ha',hay⟩ := not_disjoint_iff.mp hu
  obtain ⟨b,hb,hby⟩ := not_disjoint_iff.mp hv
  obtain ⟨hat,z,hz,htz⟩ := mem_filter.mp ha'
  have hza := hx hz
  have hzt : z ∈ tl L Ω n := mem_tl.mpr (Or.inr (ha (anchor_mono (by omega : r ≤ s) hza)))
  have hnear := parent_touch h hat hzt (tch_symm htz)
  rw [parent_self (mem_anchor.mp hza).1] at hnear
  by_contra! hn
  refine (mem_sdiff.mp hb).2 (in_window h ha (hY hby) fun k => ?_)
  have h₁ := hnear k
  have h₂ := (mem_anchor.mp hza).2 k
  have h₃ := parent_diam h hY hc hay hby k
  rw [abs_le] at h₁ h₂ h₃ ⊢
  omega

lemma anchor_bulk (hl : 180 ≤ L) (n s : ℕ) :
    ∀ᶠ j in atTop, Bk (boxes L j) n (anchor n s) := by
  filter_upwards [anchor_active hl n (s+14)] with j hj x hx
  obtain ⟨y,hy,ht⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨he,hb⟩ := mem_anchor.mp hy
  refine hj (mem_anchor.mpr ⟨he,fun k => ?_⟩)
  have h₁ : |z k-y.pos k| ≤ 14 := mem_box.mp hz k
  have h₂ := hb k
  change |z k| ≤ _
  rw [abs_le] at h₁ h₂ ⊢
  omega

lemma lift_window (n r : ℕ) : liftX n (blocks r) = anchor n r := by
  rw [blocks,liftX,image_image,anchor]
  rfl

end
end ConformalPhi4.Flow.FC.UV.Marked
