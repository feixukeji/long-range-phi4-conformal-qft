import ConformalQFT.BridgePath
import ConformalQFT.TwistAgree
import ConformalPhi4.Volume.FineBand

/-! Smooth observations on a finite sequence of continuous layers.
The transported source is the smearing of the transported density.
In particular it is measurable in each lifted region containing its
support, independently of the shell used for integration. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (OnBlocks Level regionAt down nextRegion)
open Mesh.Quotient (source error)
open Mesh.Quotient.Ordinary (Reads raised raised_lev kid_level on_plus initial applyMark SourceOn)
open private Mesh.Quotient.Ordinary.step_local from ConformalQFT.TwistAgreeRead
open FluctuationLaw (smearSource smearSource_measurable)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] BMS.finiteStep Volume.lifted

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) {B : Finset Blk} {f : Test}

namespace Agree

lemma located (hf : HasCompactSupport f) (hl : ∀ x ∈ tsupport f, Mesh.Quotient.Located B x) :
    Volume.Located B (f ∘ DCutoff.euclid) :=
  ⟨Volume.test_bc hf,fun x hx => hl (DCutoff.euclid x) (subset_tsupport f hx)⟩

lemma density {L : ℕ} (ho : Odd L) (ε : ℝ) {j : E3 → ℝ} (hj : Volume.Located B j) (i : ℕ) :
    ∃ k : E3 → ℝ, Volume.Located (regionAt L B i) k ∧
      source L ε (smearSource j) i = smearSource k := by
  refine ⟨_,hj.iterate ho (scalingDimension ε) i,?_⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [source,ih,Volume.sourceAt_succ]
    exact funext fun φ => Volume.smear_coarse (by exact_mod_cast ho.pos : (0:ℝ) < L) _ _ φ

lemma exp_local {j : E3 → ℝ} (hj : Volume.Located B j) :
    SourceOn B (Mesh.Quotient.exponent (smearSource j)) :=
  fun _ h => (Volume.smear_local hj.1 (fun x hx => h (DCutoff.euclid x) (hj.2 x hx))).exp.complex_ofReal

lemma error_local {j : E3 → ℝ} (hj : Volume.Located B j) : SourceOn B (error (smearSource j)) :=
  fun R h => (exp_local hj R h).sub measurable_const

section
variable [NeZero P.L] {J : ℕ → A.S.rg.Shell} {x : ℕ → A.S.rg.Point}
    {K : ℕ → Family} {i : ℕ}

lemma prev (h : Path A J x K (i+1)) : Path A J x K i :=
  ⟨fun j hj => h.1 j (by omega),fun j hj => h.2 j (by omega)⟩

lemma adm (h : Path A J x K i) : A.S.rg.Adm (A.S.rg.input (x i)) :=
  A.S.rg.input_adm A.budget.box ((h.1 i le_rfl).1.trans (by norm_num))

end

variable (J : A.S.rg.Shell) (y : A.S.rg.Point)
    (hy : A.S.rg.Adm (A.S.rg.input y))
    {β : Type} [MeasurableSpace β] {u : β → Sm} {X : Finset Blk}
    {W : Mesh.Quotient.Ordinary.Mark}

lemma weight (hu : OnBlocks X u) {l : Blk} (hl : l ∈ X) (c : ℝ) :
    Measurable fun t => Complex.exp (-BMS.potential Set.univ
      (A.S.rg.input y).g (A.S.rg.input y).m c (restrictSmooth 6 (by decide) {l} (u t))) := by
  have ht := A.trace_bound (X := {l}) (i := l.lev) (by simp)
  exact ((hu.read hl).apply (ht.potential_regular MeasurableSet.univ _ _ _)).neg.cexp

include hy in
lemma read_seed (B : Finset Blk) (ψ : Sm) :
    Reads (initial P.L (layer A J y) B ψ) := by
  intro β _ u X _ hu
  by_cases hx : IsPoly P.L 0 X ∧ B ⊆ X
  swap
  · simp only [initial,if_neg hx]; exact measurable_const
  have hu' : OnBlocks X (fun t => u t + ψ) := fun l hl z hz => (hu _ hl _ hz).add measurable_const
  have hk := Volume.readable_regular (A := A) (input_regular A J y hy)
  simp only [initial,if_pos hx]
  refine Finset.measurable_sum _ fun C hC => Measurable.mul
    (Finset.measurable_prod _ fun i hi => weight A y hu' ?_ (J.D.cov.C 0))
    (Finset.measurable_prod _ fun Y hY => hk β _ Y (hu'.mono ?_))
  · rw [← (Finset.mem_filter.mp hC).2]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hi).1
  exact (Extraction.mem_fams.mp (Volume.fat_info (Finset.mem_filter.mp hC).1).1).1 Y hY

include hy in
lemma read_corner {j : Sm → ℂ} (hj : Measurable j) (hw : Reads W) (hu : OnBlocks X u) :
    Measurable fun t => Mesh.Quotient.Ordinary.corner P.L ε (layer A J y) j W X (u t) := by
  have hv : OnBlocks (raised X) u := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    exact hu l hl
  have := J.M.probability
  let η (t : β) := down P.L ε (u t)
  let U := layer A J y
  let v := fun t => U.tilde (η t)
  let G := fun t Y ζ => U.K Y (η t+ζ) + j ζ * W Y (η t+ζ)
  let p := fun t i ζ => U.V (η t+ζ) i - U.tilde (η t) i
  let c := (P.L:ℝ)^(-(2*scalingDimension ε)) * J.D.cov.Cp 0
  refine Mesh.Quotient.Ordinary.step_local (Z := raised X) P.odd (raised_lev X) J.M.P U.E (v := v)
    (K := G) (p := p) (F := fun t => U.F (u t)) ?_ ?_ ?_ ?_
  · intro i hi
    have ht := hv.fine P.odd ε (Y := {i}) (by simpa using hi)
    exact weight A y ht (Finset.mem_singleton_self _) c
  · intro Y hY
    have hr := on_plus (hv.fine P.odd ε hY)
    have hk := Volume.readable_regular (A := A) (input_regular A J y hy) _ _ _ hr
    exact hk.add ((hj.comp measurable_snd).mul (hw _ _ Y (kid_level P.L (raised_lev X) hY) hr))
  · intro i hi
    have ht := hv.fine P.odd ε (Y := {i}) (by simpa using hi)
    exact (weight A y (on_plus ht) (Finset.mem_singleton_self _) (J.D.cov.C 0)).sub
      ((weight A y ht (Finset.mem_singleton_self _) c).comp measurable_fst)
  intro i hi Y
  have ht := A.trace_bound (X := {i}) (i := i.lev) (by simp)
  exact measurable_const.add ((hv.read hi).apply
    (ht.extract_regular J.D P.odd (((P.L:ℝ)^ε:ℝ) * (A.S.rg.input y).g) Y
      (stepRCoef P.L ε J.D.cov J.M.P (A.S.rg.input y))))

include hy in
lemma read_forward (B : Finset Blk) {j : Sm → ℂ} (hj : Measurable j) (hw : Reads W) :
    Reads (applyMark P.L ε (layer A J y) B j W) := by
  intro β _ u X _ hu
  by_cases hx : IsPoly P.L 0 X ∧ nextRegion P.L B ⊆ X
  · simp only [applyMark,if_pos hx]
    exact (read_corner A J y hy hj hw hu).sub (read_corner A J y hy (j := 0) measurable_const
      (W := 0) (fun _ _ _ _ _ _ => measurable_const) hu)
  simp only [applyMark,if_neg hx]
  exact measurable_const

end Agree

variable [NeZero P.L]

-- Measurability also holds for a disconnected anchor. Keep the polymer
-- hypothesis to match the interface used in the comparison theorem.
set_option linter.unusedVariables false in
theorem readable (J : ℕ → A.S.rg.Shell) (x : ℕ → A.S.rg.Point) (K : ℕ → Family)
    (hd : IsPoly P.L 0 B) (hf : HasCompactSupport f)
    (hl : ∀ x ∈ tsupport f, Mesh.Quotient.Located B x) (H : Sm) (i : ℕ) (h : Path A J x K i) :
    Mesh.Quotient.Ordinary.Reads (plain A J x B f H i).2 := by
  unfold plain
  induction i with
  | zero =>
    rw [Mesh.Quotient.Ordinary.run]
    exact Agree.read_seed A _ _ (Agree.adm A h) B H
  | succ i ih =>
    have hprev := Agree.prev A h
    have hy := Agree.adm A hprev
    obtain ⟨k,hk,he⟩ := Agree.density P.odd ε (Agree.located hf hl) i
    have hj := (smearSource_measurable hk.1).exp.complex_ofReal
    have h₁ := Agree.read_forward A (J i) (x i) hy (regionAt P.L B i)
      (j := Mesh.Quotient.exponent (smearSource k)) hj (ih hprev)
    have h₂ := Agree.read_seed A (J (i+1)) (x (i+1)) (Agree.adm A h)
      (nextRegion P.L (regionAt P.L B i)) 0
    have h₃ := Agree.read_forward A (J i) (x i) hy (regionAt P.L B i)
      (j := error (smearSource k)) (hj.sub measurable_const)
      (Agree.read_seed A (J i) (x i) hy (regionAt P.L B i) 0)
    rw [Mesh.Quotient.Ordinary.run,he]
    intro β _ u X hx hu
    exact ((h₁ β u X hx hu).sub (measurable_const.mul (h₂ β u X hx hu))).add
      (measurable_const.mul (h₃ β u X hx hu))

end
end ConformalQFT.Lattice.Bridge
