import ConformalPhi4.Volume.Gas
import ConformalPhi4.Reblock

open Finset
namespace ConformalPhi4.Volume
open Polymer Extraction Reblock Classical

variable {ι κ R S : Type*} [CommRing R] [CommRing S]

theorem integrated_off {T : ι → ι → Prop} {T' : κ → κ → Prop} {q : ι → κ}
    {x : ι} {K H : Finset ι → R} {Λ : Finset ι} {E : R → S} {v : ι → S} {p : ι → R}
    (h : At x (H-K)) {Y : Finset κ} (hy : q x ∉ Y) :
    𝒮 q T T' Λ E v H p Y = 𝒮 q T T' Λ E v K p Y := by
  unfold 𝒮 Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have he : (∏ Z ∈ C.toLeft, H Z) = ∏ Z ∈ C.toLeft, K Z := by
    refine prod_congr rfl fun Z hz => sub_eq_zero.mp (h _ (fun hx => hy ?_))
    rw [← (mem_filter.mp hc).2]
    exact mem_supp_cl (mem_union_left _ (mem_U.mpr ⟨Z,hz,hx⟩))
  rw [wgt,wgt,he]

theorem extr_off {T : ι → ι → Prop} {x : ι} {K H : Finset ι → R}
    {Λ : Finset ι} {v : ι → R} {f fi : Finset ι → ι → R} {A : Finset (Finset ι)}
    (h : ∀ {Y : Finset ι}, x ∉ Y → H Y = K Y) {X : Finset ι} (hx : x ∉ X) :
    extr T Λ v H f fi A X = extr T Λ v K f fi A X := by
  unfold extr Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have he : ∏ Y ∈ C.toLeft, Kt T v H f A Y = ∏ Y ∈ C.toLeft, Kt T v K f A Y := by
    refine prod_congr rfl fun Y hy => ?_
    have hn : x ∉ Y := by
      intro hxy
      apply hx
      rw [← (mem_filter.mp hc).2]
      exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hy,hxy⟩
    rw [Kt,Kt,h hn]
  rw [term,term,he]

end ConformalPhi4.Volume
