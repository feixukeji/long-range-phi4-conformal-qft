import ConformalQFT.TwistAgreeForward
import ConformalQFT.TwistAgreeCharge

/-! A single transfer, uniform in the orbit and the source. Its
dependence on the previous mark is confined to subsets of the children
and the small sets used for the scalar readout. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Level Lift project block parent upper lower down children Activities
  Carries Supported nextRegion)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] agreeEq
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  Volume.lifted BMS.finiteStep Volume.Slice.output initial applyMark forward seed

variable {a L : ℕ} {D X Y : Finset Blk}

def needed (L : ℕ) (X : Finset Blk) :=
  (kids L (raised X)).powerset ∪ sm L (block 0 0)

lemma needed_level (ho : Odd L) (hy : Y ∈ needed L X) : Level Y := by
  rcases mem_union.mp hy with h|h
  · exact previous_level ho (mem_powerset.mp h)
  exact ((mem_sm_iff ho.pos).mp h).1.2

def Room (a L : ℕ) (D X : Finset Blk) :=
  InWindow a (nextRegion L D) X ∧
  (∀ Y ⊆ kids L (raised X), InWindow (a*L) D Y) ∧
  (∀ Y ∈ sm L (block 0 0), InWindow a (nextRegion L Y) (nextRegion L Y))

lemma room (ho : Odd L) (hd : Level D) (hx : Level X) :
    ∀ᶠ a in atTop, Room a L D X := by
  have ht : Tendsto (fun a => a*L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n ho.pos) tendsto_id
  have hf : ∀ᶠ a in atTop, ∀ Y ∈ (kids L (raised X)).powerset, InWindow (a*L) D Y :=
    (eventually_all_finset _).mpr fun Y hY =>
      ht.eventually (in_window hd (previous_level ho (mem_powerset.mp hY)))
  have hs : ∀ᶠ a in atTop, ∀ Y ∈ sm L (block 0 0), InWindow a (nextRegion L Y) (nextRegion L Y) :=
    (eventually_all_finset _).mpr fun Y _ => in_window (next_level L Y) (next_level L Y)
  filter_upwards [in_window (next_level L D) hx,hf,hs] with a hw hc hu
  exact ⟨hw,fun Y hy => hc Y (mem_powerset.mpr hy),hu⟩

lemma zero_twist (a : ℕ) : twistedField a 0 := by
  intro x w
  change (0:ℝ) = _ * 0
  rw [mul_zero]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    (ho : Odd L) (hl : 43 ≤ L) [NeZero a] (ha : Odd a) (hsize : 29 ≤ a)
    {ε κ c g m : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5))

include hB hF hl hsize in
theorem transfer_eq (k : ℕ) (hd : IsPoly L 0 D) (hr : Room a L D X)
    {j : Sm → ℝ} {M : ℝ} (hj : Atomic D j M)
    (p : PairData (a*L)) (q : Data) (hc : Carries p.2 D) (hu : Supported p.2) (hw : Reads q.2)
    (heq : ∀ Y ∈ needed L X, p.1 = q.1 ∧ Same p.2 q.2 Y) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    let P := transfer hs S g m k ha D j p
    let Q := update L ε (layer S g m k) (layer S g m (k+1)) D j q
    S.Tuned g m → P.1 = Q.1 ∧ Same P.2 Q.2 X := by
  intro S inst P Q h
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have hL : 1 < S.L := by change 1 < L; omega
  have he₁ := (heq ∅ (mem_union_left _ (mem_powerset.mpr (empty_subset _)))).1
  have he₂ := charge_eq hs hB hF hn ho hl ha hsize he (κ := κ) (c := c)
    g m k hu hc hw hr.2.2 (fun Y hY => (heq Y (mem_union_right _ hY)).2)
  have hW : Descends L p.2 q.2 X :=
    fun Y hY => (heq Y (mem_union_left _ (mem_powerset.mpr hY))).2
  have hmain := advance hs hB hF hn ho hl ha hsize he k hr.1 (source_exp hj) hw hW hc hu h
  have hsize' := hsize.trans (Nat.le_mul_of_pos_right a ho.pos)
  let U : Activities (a*L) := seed hs S g m k (ha.mul S.odd) D 0
  let V := initial L (layer S g m k) D 0
  have hseed : Descends L U V X := by
    intro Y hY φ hp
    exact seed_eq hs hB hF hn ho hl (ha.mul ho) hsize' he hd (hr.2.1 _ hY) k
      (zero_twist _) hp h
  have hcarry : Carries U D :=
    seed_carries hs (S := S) (ha := ha.mul S.odd) (g := g) (m := m) (k := k) 0 D
  have hsupp : Supported U :=
    seed_supported hs (S := S) (ha := ha.mul S.odd) (g := g) (m := m) (k := k) hL hd 0
  have herror := advance hs hB hF hn ho hl ha hsize he k hr.1 (source_error hj)
    (read_initial h k D 0) hseed hcarry hsupp h
  have hnxt : IsPoly L 0 (nextRegion L D) :=
    isPoly_blockAtLayer ho.pos (Volume.cover_poly ho hd)
  refine ⟨congrArg₂ (· + ·) he₁ he₂,fun φ hp => ?_⟩
  have hunit := seed_eq hs hB hF hn ho hl ha hsize he hnxt hr.1 (k+1) (zero_twist _) hp h
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (hmain φ hp) (congrArg₂ (· * ·) he₂ hunit))
    (congrArg₂ (· * ·) he₁ (herror φ hp))

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
