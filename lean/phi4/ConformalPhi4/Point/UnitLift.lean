import ConformalPhi4.Point.TorusCollect
import ConformalPhi4.Point.UnitPrice

/-! 多标记单位系数的提升，局部一致性先在含所有子集的
固定小窗上同时取得，再作混合差分。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Polymer Extraction Ins Classical
open Point.Labels
local instance (priority := high) contactsEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2100000
set_option maxRecDepth 5400
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι}
  {B X : Finset Blk} {y : Blk} {n : ℕ}
  {w : Sequence} {k : Data A}

omit [NeZero P.L] in
lemma eval_attach (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B X : Finset Blk)
    (K : Data A) (φ : Sm) :
    evalData A (attach A g m n B K) X φ =
      unitA (Tch P.L) X (plainV A g m n φ) (plainData A K φ) B X :=
  unit_congr (fun _ hi => congrArg (fun z => Complex.exp (-z))
    (read_plain _ _ _ (singleton_subset_iff.mpr hi))) (fun _ hy => read_plain _ _ _ hy) _

theorem unit_corner_agrees (hc : A.Critical g m) (n : ℕ) (hb : Level B) (hw : Agrees A w k) :
    Agrees A (fun a _ => siteAttach a A g m n B (torusK A g m n a + w a))
      (attach A g m n B (A.bulkInput g m n + k)) := by
  intro X hx
  obtain ⟨r,hx',hb'⟩ := ((window_eventually hx).and (window_eventually hb)).exists
  have hu : ∀ᶠ a : ℕ in atTop, ∀ Y ∈ X.powerset, ∀ [NeZero a], ∀ φ ∈ periodicSet (a:ℝ),
      w a (project a Y) φ = evalData A k Y φ :=
    (eventually_all_finset _).mpr fun Y hY => hw Y (fun x h => hx x (mem_powerset.mp hY h))
  filter_upwards [hu,eventually_ge_atTop 29,eventually_ge_atTop (2*r+2)] with a hW ha hs _ φ hp
  rw [eval_attach]
  obtain ⟨p,hi,he,hp',hl,hlev⟩ := window_repr hs
  have hn := he X hx'
  have hm := he B hb'
  by_cases hB : project a B ⊆ project a X
  swap
  · have hnb : ¬ B ⊆ X := fun h => hB (projection_subset a h)
    refine Eq.trans (b := (0:ℂ)) ?_ ?_
    · exact by_contra fun h => hB (unit_contains h)
    exact (by_contra fun h => hnb (unit_contains h)).symm
  have hsub := chart_contains a hx'
  have hv (i) (_ : i ∈ project a X) : plainV A g m n φ (p i) = siteWeight a A g m n φ i := by
    rw [lift_site A g m n hp,hp']
  have ht (i) (hi : i ∈ project a X) (j) (hj : j ∈ project a X) :
      Tch P.L (p i) (p j) ↔ Adj i j :=
    (same_touch P.odd.pos (hlev _) (hlev _)).trans (hl.adj_iff (hsub hi) (hsub hj)).symm
  have hk (Y) (hy : Y ⊆ project a X) : plainData A (A.bulkInput g m n) φ (Y.image p) =
      atField (torusK A g m n a) φ Y := by
    rw [atField,torusK_eq hc n ha (hl.mono (hy.trans hsub)) hp,
      show block 0 ∘ (Blk.pos ∘ p) = p from funext fun i => Blk.ext (hlev i).symm rfl]
    rfl
  have hw' (Y) (hy : Y ⊆ project a X) : plainData A k φ (Y.image p) = atField (w a) φ Y := by
    have hh : Y.image p ⊆ X := hn ▸ image_mono p hy
    have hq := hW _ (mem_powerset.mpr hh) φ hp
    rw [project_section hp'] at hq
    exact hq.symm
  have hK (Y) (hy : Y ⊆ project a X) : plainData A (A.bulkInput g m n+k) φ (Y.image p) =
      atField (torusK A g m n a+w a) φ Y := congrArg₂ (· + ·) (hk Y hy) (hw' Y hy)
  have hu := unit_image hi ht hB hv hK
  rw [hn,hm] at hu
  exact hu.symm

def seqContacts (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk)
    (W : ι → Sequence) (s : Finset ι) : Sequence :=
  fun a _ => siteContacts a A g m n B (fun i => W i a) s

variable {W : ι → Sequence} {v : ι → Data A} {b : ι → Blk}

theorem agrees_contacts (hc : A.Critical g m) (n : ℕ) (hb : Level B)
    (hw : ∀ i ∈ s, Agrees A (W i) (v i)) :
    Agrees A (seqContacts A g m n B W s) (contacts A g m n B v s) := by
  intro X hx
  have h (t) (ht : t ∈ s.powerset) := unit_corner_agrees hc n hb
    (agrees_sum (w := W) (u := v) (s := t) (fun i hi => hw i (mem_powerset.mp ht hi))) X hx
  filter_upwards [(eventually_all_finset _).mpr h] with a ha _ φ hp
  simp only [seqContacts,siteContacts,contacts,Point.Labels.mixed,Point.Labels.coeff,
    Finset.sum_apply,Pi.smul_apply,corners,evalData]
  exact sum_congr rfl fun t ht => congrArg (((-1:ℤ)^(s \ t).card) • ·) (ha t ht φ hp)

theorem before_contacts (room : Room A) (hc : A.Critical g m) (n : ℕ)
    (hB : IsPoly P.L 0 B) (hw : ∀ i ∈ s, BeforeShift A {b i} (W i) (v i))
    (hr : ∀ X, Regular (contacts A g m n B v s X))
    (hs : SupportedOnPolymers P.L 0 (contacts A g m n B v s))
    (hy : y ∈ B) :
    BeforeShift A {y} (seqContacts A g m n B W s) (contacts A g m n B v s) := by
  choose! c hh using fun i hi => (hw i hi).bound
  refine ⟨Wick.single_poly _ (hB.2 _ hy),readable_regular hr,fun X hx _ =>
    hs _ (fun he => hx he.2) _,⟨sitePrice P B s c,?_⟩,
    agrees_contacts hc n hB.2 (fun i hi => (hw i hi).localEq)⟩
  filter_upwards [(eventually_all_finset s).mpr hh,eventually_ge_atTop 29] with a ht ha _
  refine ⟨contacts_norm room ha hc n hB (w := fun i => W i a)
    (fun i hi => (ht i hi).1) (fun i hi => ⟨_,(ht i hi).2 _ (mem_singleton_self _)⟩),?_⟩
  intro z hz Y hn
  funext φ
  change atField (siteContacts a A g m n B (fun i => W i a) s) φ Y = 0
  rw [siteContacts_at]
  exact part_anchor _ _ _ _ _ (residue_mem_project _ ((mem_singleton.mp hz).symm ▸ hy)) Y hn

end
end ConformalPhi4.Volume
