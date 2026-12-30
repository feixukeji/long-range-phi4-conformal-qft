import ConformalPhi4.Volume.Subcorner
import ConformalPhi4.Volume.ReadableCorner
import ConformalPhi4.Volume.SingleInterface
import ConformalPhi4.Volume.TerminalInterface

/-! Local agreement on every fixed ordinary polymer, and a single
uniform bound. No equality is required on the winding polymers. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε}

abbrev Sequence := ∀ a, [NeZero a] → Activities a

def Agrees (A : D.Dynamics P ε) (w : Sequence) (k : Data A) :=
  ∀ X, Level X → ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet (a:ℝ),
    w a (project a X) φ = evalData A k X φ

structure Fits (A : D.Dynamics P ε) (B : Finset Blk) (w : Sequence) (k : Data A) : Prop where
  poly : IsPoly P.L 0 B
  read : Readable A k
  valid : ∀ X, ¬ Level X → k X 0 = 0
  bound : ∃ b, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], NormBound A (2*P.κ) (w a) b ∧ Carries (w a) B
  localEq : Agrees A w k

variable {k : Data A} {B X : Finset Blk} {y : Blk} {w : Sequence}

theorem agrees_anchor (hy : y.lev = 0) (h : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], AnchoredEq A (w a) k y) :
    Agrees A w k := by
  intro X hx
  have hs : Level (insert y X) := by
    intro x h; rcases mem_insert.mp h with rfl|h
    · exact hy
    exact hx _ h
  obtain ⟨r,hr⟩ := (window_eventually hs).exists
  have hX : X ⊆ window r := (subset_insert _ _).trans hr
  filter_upwards [h,eventually_ge_atTop (2*r+2)] with a hh ha _ φ hp
  have he : unchart a r (residue a y) = y.pos := by
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (hr (mem_insert_self _ _))
    subst y; exact unchart_eq ha hb
  have hf : RootedAt y (project a X) (unchart a r) :=
    ⟨(chart_lift ha).mono (chart_contains _ hX),fun _ => he⟩
  rw [hh _ _ hf φ hp,chart_section ha hX]

theorem fits_initial {v : Family A} (h : Input A (2*P.κ) B v) (hy : y ∈ B) :
    Fits A B (fun a _ => initialMark a A (values v) y) (values v) := by
  refine ⟨h.1,readable_regular h.2.1.2.2,fun X hx => h.2.1.1 X (fun hh => hx hh.2) _,
    ⟨_,Eventually.of_forall fun a _ => ⟨initialMark_norm a h hy,Carries.initial h y⟩⟩,
    agrees_anchor (h.1.2 y hy) ?_⟩
  filter_upwards [eventually_ge_atTop 3] with a ha _ using initialMark_eq ha h hy

lemma Fits.limit (h : Fits A B w k) :
    ∃ b y, (∀ᶠ q : ℕ in atTop, NormBound A (2*P.κ) (w (q+3)) b) ∧
      LocalLimit (fun q => w (q+3)) y (fun X => k X 0) := by
  obtain ⟨b,hb⟩ := h.bound
  obtain ⟨y,hy⟩ := h.poly.1.1
  have ht : Tendsto (fun q : ℕ => q+3) atTop atTop := tendsto_atTop_mono (fun _ => by simp)
    tendsto_id
  have hh := ht.eventually hb
  refine ⟨b,y,hh.mono fun q hq => (hq).1,h.poly.2 _ hy,hh.mono fun q hq =>
    (hq).2 y hy,h.valid,fun X hx => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually (h.localEq X hx)] with q hq
  rw [hq _ (periodic_zero _),evalData,map_zero]

variable [NeZero P.L]
local instance (priority := high) fitsSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

set_option maxHeartbeats 600000 in
lemma Agrees.inChart (h : Agrees A w k) (r : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
      Matches A (w (a*P.L)) k (chart a r) (unchart a r) := by
  let U := (window r).image (blockAtLayer 1)
  have hl : ∀ x ∈ U, x.lev = 0+1 := by
    intro x hx; obtain ⟨z,_,rfl⟩ := mem_image.mp hx; rfl
  have hu : ∀ Y ⊆ kids P.L U, Level Y := fun Y hy x hx => by
    have hz := (mem_kids P.odd hl).mp (hy hx)
    exact Nat.succ.inj (hl _ hz)
  have ht : Tendsto (fun a : ℕ => a*P.L) atTop atTop := tendsto_atTop_mono
    (fun a => Nat.le_mul_of_pos_right a P.odd.pos) tendsto_id
  have H := (eventually_all_finset (kids P.L U).powerset).mpr
    (fun Y hY => ht.eventually (h Y (hu Y (mem_powerset.mp hY))))
  filter_upwards [H,eventually_ge_atTop (2*r+2),eventually_ge_atTop 3] with a hh ha ha0 _ Y hy φ hp
  have hc := chart_lift ha
  have he : (chart a r).image (block 1 ∘ unchart a r) = U := by
    have ht := chart_section ha (subset_refl (window r))
    rw [project_chart] at ht
    unfold U
    conv_rhs => rw [← ht,image_image]
    rfl
  have hz : Y.image (lower P.L (unchart a r)) ⊆ kids P.L U := by
    rw [← he,← children_kids P.odd hc]
    exact image_mono _ (fun i hi => mem_child_chart.mpr (hy (mem_image_of_mem _ hi)))
  have heq : project (a*P.L) (Y.image (lower P.L (unchart a r))) = Y :=
    (hc.children (by omega) P.odd (by exact_mod_cast P.L1) |>.mono
      (show Y ⊆ children P.L (chart a r) from
        fun i hi => mem_child_chart.mpr (hy (mem_image_of_mem _ hi)))).project_blocks 0
  have hh' := hh _ (mem_powerset.mpr hz) φ hp
  rw [heq] at hh'
  exact hh'

end
end ConformalPhi4.Volume
