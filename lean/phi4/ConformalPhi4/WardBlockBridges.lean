import ConformalPhi4.WardBlockTorusLimit

/-! A terminal bound in terms of the minimum connected support containing the two anchors. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} 
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) bridgeEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)

open GasLog
variable {X Y : Finset (Site a)} {i j : Site a} {d : ℕ}

def Spans (i j : Site a) (d : ℕ) : Prop :=
  ∀ Z, Conn Adj Z → i ∈ Z → j ∈ Z → d ≤ Z.card

omit [NeZero a] [NeZero P.L] in
lemma touching_conn (hX : Conn Adj X) (hY : Conn Adj Y) (h : ¬ Apart Adj X Y) :
    Conn Adj (X ∪ Y) := by
  have ht := attach_conn (fun _ _ => adj_symm) hX (C := {Y})
    (fun Z hz => (mem_singleton.mp hz).symm ▸ h)
    (fun Z hz => (mem_singleton.mp hz).symm ▸ hY)
  rw [show X ∪ Y = X ∪ U ({Y} : Finset (Finset (Site a))) by ext; simp [U]]
  exact ht

omit [NeZero P.L] in
lemma Spans.gap (h : Spans i j d) (hX : Conn Adj X) (hY : Conn Adj Y)
    (hi : i ∈ X) (hj : j ∈ Y) :
    Gap Adj univ X Y (d - (X.card + Y.card)) := by
  intro W hW
  obtain ⟨hW',ha,hb⟩ := mem_filter.mp hW
  have hw := (mem_filter.mp hW').2
  obtain ⟨u,hu,hw₁⟩ := not_disjoint_iff.mp ha
  obtain ⟨v,hv,hw₂⟩ := not_disjoint_iff.mp hb
  obtain ⟨s,hs,hs'⟩ := (mem_filter.mp hu).2
  obtain ⟨t,ht,ht'⟩ := (mem_filter.mp hv).2
  have h₁ := touching_conn hX hw (fun H => H _ hs _ hw₁ hs')
  have h₂ := touching_conn h₁ hY
    (fun H => H v (mem_union_right _ hw₂) t ht (adj_symm ht'))
  have h₃ := (h _ h₂ (mem_union_left _ (mem_union_left _ hi)) (mem_union_right _ hj)).trans
    (card_union_le _ _)
  have h₄ := card_union_le X W
  omega

def clusterFactor (P : Plan N) (ε : ℝ) := max 1 ((2/Real.log 2)*(6*endCost P ε))

lemma clusterFactor_pos (P : Plan N) (ε : ℝ) : 0 < clusterFactor P ε :=
  zero_lt_one.trans_le (le_max_left ..)

def link (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (X Y : Finset (Site a)) : ℝ :=
  let r := terminal a A g m n
  (if Apart Adj X Y then r (X ∪ Y) else 0) - r X * r Y

include hc ha rt in
theorem link_bound (h : Spans i j d) (hX : Conn Adj X) (hY : Conn Adj Y)
    (hi : i ∈ X) (hj : j ∈ Y) (n : ℕ) :
    2^d * |link a A g m n X Y| ≤ clusterFactor P ε * 4^(X.card+Y.card) := by
  have hu := terminal_bounds rt hc n ha X
  let s := X.card+Y.card
  have h₀ : 0 ≤ clusterFactor P ε := (clusterFactor_pos P ε).le
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  by_cases hp : Apart Adj X Y
  · have hd : Disjoint X Y :=
      disjoint_left.mpr fun x hx hy => hp x hx x hy (adj_refl x)
    have he : |link a A g m n X Y| ≤ clusterFactor P ε * 2^s / 2^(d-s) := by
      rw [link,if_pos hp]
      refine (hu.2.2.2 Y _ hd (h.gap hX hY hi hj)).trans ?_
      refine le_trans (b := ((2/Real.log 2)*(6*endCost P ε)) * 2^s / 2^(d-s)) ?_
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
          (by positivity)) (by positivity))
      unfold s; exact le_of_eq (by ring)
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show d ≤ d-s+s by omega)) he (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp; exact mul_comm _ _
  have hl : d ≤ s := (h _ (touching_conn hX hY hp)
    (mem_union_left _ hi) (mem_union_right _ hj)).trans (card_union_le _ _)
  have hv := terminal_bounds rt hc n ha Y
  have he : |link a A g m n X Y| ≤ 2^s := by
    rw [link,if_neg hp,zero_sub,abs_neg,abs_of_pos (mul_pos hu.1 hv.1),pow_add]
    exact mul_le_mul hu.2.1 hv.2.1 hv.1.le (by positivity)
  exact (mul_le_mul (pow_le_pow_right₀ one_le_two hl) he (abs_nonneg _) (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (le_max_left ..))

end
end ConformalPhi4.Volume
