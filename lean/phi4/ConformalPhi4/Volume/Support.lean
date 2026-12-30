import ConformalPhi4.Volume.Step

/-! Support of each summand after integrating and extracting. Fine and coarse
lattices have different types. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Reblock Classical

variable {ι κ R S : Type*} [CommRing R] [CommRing S]

lemma reblock_conn {T : ι → ι → Prop} {T' : κ → κ → Prop} {q : ι → κ}
    {Λ : Finset ι} {E : R → S} {v : ι → S} {K : Finset ι → R} {P : ι → R}
    (hq : ∀ x y, T x y → T' (q x) (q y)) (h0 : E 0 = 0)
    (hK : ∀ X, ¬ Conn T X → K X = 0) {Z : Finset κ} (hZ : ¬ Conn T' Z) :
    𝒮 q T T' Λ E v K P Z = 0 := by
  refine Step.act_conn (fun C _ hne a ha => ?_) hZ
  rcases a with X | i
  · have hc : Conn T X := by
      by_contra hx
      apply hne
      rw [wgt]; split
      · rw [prod_eq_zero (mem_toLeft.mpr ha) (hK X hx),zero_mul,h0,zero_mul]
      · rfl
    exact conn_map hc q (fun x _ y _ => hq x y)
  · exact Step.conn_singleton T' _

lemma extract_conn {T : ι → ι → Prop} {Λ : Finset ι} {v : ι → R}
    {J : Finset ι → R} {f fi : Finset ι → ι → R} {A : Finset (Finset ι)}
    (hJ : ∀ X, ¬ Conn T X → J X = 0) (hA : ∀ W ∈ A, Conn T W)
    {Z : Finset ι} (hZ : ¬ Conn T Z) :
    extr T Λ v J f fi A Z = 0 := by
  refine Step.act_conn (fun C hC hne a ha => ?_) hZ
  rcases a with X | W
  · change Conn T X
    by_contra hn
    have he : Jp T f A X = 0 :=
      Step.act_conn (fun _ hs _ W hw => hA W (hs hw)) hn
    have hk : Kt T v J f A X = 0 := by rw [Kt,hJ X hn,he,mul_zero,sub_zero]
    apply hne
    rw [term]
    split
    · rw [prod_eq_zero (mem_toLeft.mpr ha) hk,mul_zero,zero_mul]
    · rfl
  · exact hA W (inr_mem_disjSum.mp (hC ha))

def Supported {a : ℕ} {V : Type} [Zero V] (K : Pol a V) := ∀ X, ¬ Conn Adj X → K X = 0

namespace Slice
variable {a L : ℕ} [NeZero a] [NeZero L] (s : Slice a L) (γ : Measure Sm)
  {K k l : Pol (a*L) (Sm → ℂ)}

theorem integrated_supported (hL : 1 < L) (hK : Supported K) :
    Supported (s.integrated γ K) := by
  intro X hX
  exact reblock_conn (q := parent a L) (T := Adj) (T' := Adj) (K := K) (v := s.v)
    (P := s.p) (Λ := univ) (fun _ _ => parent_adj hL)
    (E := fun f : Sm → ℂ => ∫ ζ, f ζ ∂γ) (by simp) hK hX

theorem output_supported (hL : 1 < L) (hK : Supported K) :
    Supported (s.output γ K) := by
  intro X hX
  exact mul_eq_zero_of_right _ (extract_conn (s.integrated_supported γ hL hK)
    (fun W hW => (mem_filter.mp hW).2.1) hX)

theorem linear_supported (hL : 1 < L) (hK : Supported K) (hk : Supported k) :
    Supported (s.linear γ K k) := by
  have hh : Supported (K+k) := fun X hx => by simp [hK X hx,hk X hx]
  intro X hx
  rw [linear,Pi.sub_apply,s.output_supported γ hL hh X hx,s.output_supported γ hL hK X hx,sub_zero]

theorem joint_supported (hL : 1 < L) (hK : Supported K) (hk : Supported k) (hl : Supported l) :
    Supported (s.joint γ K k l) := by
  have hh : Supported (K+k) := fun X hx => by simp [hK X hx,hk X hx]
  have he : s.joint γ K k l = s.linear γ (K+k) l - s.linear γ K l := by
    unfold joint linear; abel
  intro X hx
  rw [he,Pi.sub_apply,s.linear_supported γ hL hh hl X hx,
    s.linear_supported γ hL hK hl X hx,sub_zero]

end Slice
end
end ConformalPhi4.Volume
