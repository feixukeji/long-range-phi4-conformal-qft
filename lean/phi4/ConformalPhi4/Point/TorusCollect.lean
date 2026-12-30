import ConformalPhi4.Point.UnitMap

/-! 收集系数在周期体积上的范数。先在小球上估计，
再把方向半径还原。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Polymer Extraction Ins Classical
open Point.Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a]
  {ι : Type} [DecidableEq ι] {s : Finset ι}
  {B : Finset Blk} {y : Blk} {n : ℕ} {K : Activities a}
  {w : ι → Activities a} {c : ι → ℝ}

section
local instance (priority := high) contactSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
lemma site_local (hl : Local K) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) :
    Local (siteAttach a A g m n B K) := by
  apply local_of_parametric
  intro β _ u X hu
  refine Finset.measurable_sum _ fun C hC => Measurable.mul
    (Finset.measurable_prod _ fun i hi => hu.bare _ _ _ ?_)
    (Finset.measurable_prod _ fun Y hy => hl.eval ?_)
  · rw [← (mem_filter.mp hC).2]; exact mem_union_left _ (mem_sdiff.mp hi).1
  have hh := (mem_fams.mp (fat_info (mem_filter.mp hC).1).1).1 Y hy
  rintro z ⟨b,hb,hz⟩; exact hu z ⟨b,hh hb,hz⟩

end

lemma site_bound (H : A.Critical g m) (he : P.A*ε ≤ 1) (n : ℕ) (hb : IsPoly P.L 0 B)
    (hk : NormBound A P.κ K 1) :
    NormBound A P.κ (siteAttach a A g m n B K) (unitPrice ((P.L:ℝ)^5) 1 B.card) := by
  obtain ⟨hL,hs,k,_,hr,hj⟩ := hk
  have hl : 1 ≤ (P.L:ℝ)^5 := one_le_pow₀ P.L1.le
  refine seed_norm (site_local hL A g m n B) ?_
    (k := unitCap k (project a B)) ⟨unitCap_nonneg hr.nonneg _,fun x => ?_⟩
    (unit_jet (siteLine H he n) P.κp.le hr.nonneg hj _)
  · intro X hX
    funext φ
    exact by_contra fun h => hX (unit_conn (fun _ _ => adj_symm) (projected_conn P.odd.pos hb)
      (support_at hs φ) h)
  exact (unit_total hl hr (by norm_num) _ _).trans (price_mono hl (by norm_num) card_image_le)

variable [NeZero P.L]

lemma contacts_scale (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (hw : ∀ i ∈ s, ∃ x, At x (w i)) (z : ι → ℂ) :
    siteContacts a A g m n B (Point.Labels.scaled w z) s =
      (∏ i ∈ s, z i) • siteContacts a A g m n B w s := by
  have h : Separate (siteAttach a A g m n B) (torusK A g m n a) w s := by
    intro i hi t ht _ c z
    obtain ⟨x,hx⟩ := hw i hi
    exact attach_site_linear hx A g m n B z
  exact h.scale z

def siteRadius (s : Finset ι) (c : ι → ℝ) := (2*(1 + ∑ i ∈ s, |c i|))⁻¹

omit [DecidableEq ι] in
lemma siteRadius_pos (s : Finset ι) (c : ι → ℝ) : 0 < siteRadius s c := by
  unfold siteRadius; positivity

def sitePrice (P : Plan N) (B : Finset Blk) (s : Finset ι) (c : ι → ℝ) :=
  ‖(((siteRadius s c:ℝ):ℂ)^s.card)⁻¹‖ * (2^s.card * unitPrice ((P.L:ℝ)^5) 1 B.card)

theorem contacts_norm (room : Room A) (ha : 29 ≤ a) (H : A.Critical g m)
    (n : ℕ) (hb : IsPoly P.L 0 B)
    (hw : ∀ i ∈ s, NormBound A P.κ (w i) (c i)) (hx : ∀ i ∈ s, ∃ x, At x (w i)) :
    NormBound A P.κ (siteContacts a A g m n B w s) (sitePrice P B s c) := by
  let z := (siteRadius s c : ℂ)
  have hp := siteRadius_pos s c
  have hc : NormBound A P.κ (torusK A g m n a) (1/54) := by
    obtain ⟨hk,ht⟩ := torusK_uniform room H n ha
    have hl : 1 ≤ (P.L:ℝ)^5 := one_le_pow₀ P.L1.le
    exact ⟨torusK_local A g m n,torusK_supported A g m n,_,
      jetCost_supported (torusK_supported A g m n) _ _,
      ht.weaken (zero_le_one.trans hl)
        ((le_mul_of_one_le_left (zero_le_one.trans hl) one_le_two).trans room.weight),
      fun X => (hk X).1⟩
  have hh : NormBound A P.κ (siteContacts a A g m n B (Point.Labels.scaled w (fun _ => z)) s)
      (2^s.card * unitPrice ((P.L:ℝ)^5) 1 B.card) := by
    refine NormBound.coefficient fun t ht => site_bound H room.small n hb ?_
    refine (hc.add (NormBound.sum (s := t) fun i hi => (hw i (ht hi)).scale z)).mono_price ?_
    have h₀ : (∑ i ∈ t, c i) ≤ 1 + ∑ i ∈ s, |c i| :=
      (sum_le_sum fun _ _ => le_abs_self _).trans
        ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans
          (le_add_of_nonneg_left zero_le_one))
    rw [← mul_sum,show ‖z‖ = siteRadius s c from (Complex.norm_real _).trans (Real.norm_of_nonneg hp.le)]
    have he : siteRadius s c * (1 + ∑ i ∈ s, |c i|) = 1/2 := by
      have hn : 0 < 1 + ∑ i ∈ s, |c i| := by positivity
      unfold siteRadius
      field_simp
    linarith only [he,mul_le_mul_of_nonneg_left h₀ hp.le]
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have ht := hh.scale (z^s.card)⁻¹
  rw [contacts_scale A g m n B hx,prod_const,inv_smul_smul₀ (pow_ne_zero _ hz)] at ht
  exact ht

end
end ConformalPhi4.Volume
