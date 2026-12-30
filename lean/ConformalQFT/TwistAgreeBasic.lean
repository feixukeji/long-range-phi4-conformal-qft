import ConformalQFT.TwistedOrdinary
import ConformalPhi4.Volume.ReadableCorner

/-! Local measurability on the ordinary lattice. The finite Wick sum
uses only evaluations at sites in the blocks. In particular its
measurability needs no quantitative bounds on the covariance. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (OnBlocks Level)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation

def Reads (W : Mark) := ∀ (β : Type) [MeasurableSpace β] (u : β → Sm) (X : Finset Blk),
  Level X → OnBlocks X u → Measurable fun t => W X (u t)

variable {β : Type} [MeasurableSpace β] {u : β → Sm} {X D : Finset Blk}
    {S : System} {g m : ℝ} {H L : ℕ}

lemma read_weight (hu : OnBlocks X u) {x : Blk} (hx : x ∈ X)
    (hH : Odd H) (g m : ℂ) (c : ℝ) :
    Measurable fun t => blockWeight H g m c (u t) x := by
  have he : BMS.Order.StepReg.Reg 9 (fun φ : Patch {x} =>
      Complex.exp (-meshPotential H ∅ g m c φ)) :=
    (potential_reg 9 hH (by decide) ∅ g m c).neg.exp
  obtain ⟨V,hV⟩ := he
  exact (hu.read hx).apply ⟨BMS.Order.nine V,hV⟩

private lemma wick_cont (w : Kernels) (C : Site → ℝ) (z : Site) :
    Continuous fun p : ℝ × ℝ => wickPair w C z p.1 p.2 := by
  unfold wickPair W33 W22 W11
  fun_prop

attribute [local irreducible] wickPair readSite

private lemma read_one (hH : Odd H) (hu : OnBlocks X u) (hx : IsPoly L 0 X)
    (y : Site) (hy : y ∈ region H X) : Measurable fun t =>
      readSite H (restrictSmooth 6 (by decide) X (u t)) y := by
  have h := funext fun t => read_smooth hH hx (u t) hy
  rw [h]
  exact hu (siteBlock H 0 y) ((siteBlock_mem hH hx.2 y).mpr hy)
    (point H y).ofLp (siteBlock_point hH 0 y)

lemma read_pair (hH : Odd H) (hu : OnBlocks X u) (hx : IsPoly L 0 X)
    (w : Kernels) (C : Site → ℝ) (z : Site × Site) (hz : z ∈ pairs H 0 X) :
    Measurable fun t => pairValue H w C (restrictSmooth 6 (by decide) X (u t)) z := by
  rw [pairs,mem_filter,mem_product] at hz
  have h₁ := read_one hH hu hx z.1 hz.1.1
  have h₂ := read_one hH hu hx z.2 hz.1.2
  unfold pairValue
  exact (wick_cont w C (z.1-z.2)).measurable.comp (h₁.prodMk h₂)

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

lemma read_bulk (h : S.Tuned g m) (k : ℕ) (hu : OnBlocks X u) :
    Measurable fun t => evalBulk S g m k X (u t) := by
  by_cases hx : IsPoly S.L 0 X
  swap
  · simp only [evalBulk,bulk_supported h _ _ hx]
    exact measurable_const
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  have hr := Volume.restrict_meas (by decide : 2 ≤ 6) (Y := X) (f := u) (fun _ => hu.read)
  have ho : Odd (depth S k) := S.odd.pow
  have hm := ((h k).2.1.1.2.2.2 X hx).smooth.continuous.measurable.comp hr
  simp only [evalBulk,bulk,Input.activity,Q.weighted,meshQ,if_pos hx]
  refine Measurable.add (Measurable.mul ?_ ?_) hm
  · exact (measurable_const.mul (Finset.measurable_sum _ (read_pair ho hu hx _ _))).div_const _
  exact (((potential_smooth ho (by decide : 4 ≤ 6) ∅ _ _ _).continuous.measurable.comp hr).neg).cexp

lemma read_counter (S : System) (g m : ℝ) (k : ℕ) (hu : OnBlocks X u)
    {l : Blk} (hl : l ∈ X) (W : Finset Blk) :
    Measurable fun t => localFull S g m k (u t) W l := by
  obtain ⟨V,hV⟩ := counter_reg S g m k W l
  exact (hu.read hl).apply ⟨BMS.Order.nine V,hV⟩

lemma read_initial (h : S.Tuned g m) (k : ℕ) (D : Finset Blk) (ψ : Sm) :
    Reads (initial S.L (layer S g m k) D ψ) := by
  intro β _ u X _ hu
  by_cases hx : IsPoly S.L 0 X ∧ D ⊆ X
  swap
  · simp only [initial,if_neg hx]; exact measurable_const
  have hu' : OnBlocks X (fun t => u t + ψ) := fun l hl y hy => (hu _ hl _ hy).add measurable_const
  simp only [initial,if_pos hx]
  refine Finset.measurable_sum _ fun C hC => Measurable.mul
    (Finset.measurable_prod _ fun i hi => read_weight hu' ?_ (H := depth S k) S.odd.pow _ _ _)
    (Finset.measurable_prod _ fun Y hy => read_bulk h k (hu'.mono ?_))
  · rw [← (mem_filter.mp hC).2]
    exact mem_union_left _ (mem_sdiff.mp hi).1
  exact (Extraction.mem_fams.mp (Volume.fat_info (mem_filter.mp hC).1).1).1 Y hy

lemma Reads.eq {W : Mark} (hw : Reads W) (hx : Level X) {φ ψ : Sm}
    (he : ∀ l ∈ X, ∀ y ∈ cb l, (φ:E3 → ℝ) y = (ψ:E3 → ℝ) y) :
    W X φ = W X ψ :=
  Volume.onBlocks_congr (fun β _ u => hw β u X hx) he

lemma region_poly (ho : Odd L) (hd : IsPoly L 0 D) (i : ℕ) :
    IsPoly L 0 (Volume.regionAt L D i) := by
  induction i with
  | zero => exact hd
  | succ i ih =>
    rw [Volume.regionAt_succ]
    exact isPoly_blockAtLayer ho.pos (Volume.cover_poly ho ih)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
