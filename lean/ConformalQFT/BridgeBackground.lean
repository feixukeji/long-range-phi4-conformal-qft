import ConformalQFT.BridgePath
import ConformalQFT.BridgeMix

/-! Closure of the periodic background estimate, and exact integration
of a single shell with the vacuum factor retained. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported JetBd jetCost RootBound Room stepCost diskRadius
  diskRate pCost fibreLoss latticeBase nextBudget shortBudget Slice down inNoise)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Dg Volume.fibreLoss RG.Shell.step

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a]

theorem initial_valid (b m : ℝ) (C : Sm) : valid A (A.start b m) C (fun _ _ => 0) := by
  intro a _ _
  constructor
  · refine ⟨fun X => Subring.zero_mem _,fun _ _ => rfl,fun _ _ _ => by simp,?_,?_⟩
    · simp only [jetCost,Pi.zero_apply,Volume.cost_zero,ENNReal.toReal_zero]
      exact fun _ => JetBd.zero _ _ _
    exact ⟨fun _ => ENNReal.toReal_nonneg,fun i => by
      norm_num [Volume.rootSum,jetCost,Volume.cost_zero]⟩
  intro X f hx φ hp
  change 0 = stepInputK P.L 0 C (A.S.rg.input (A.path b m 0)) _ _
  rw [DCutoff.Dynamics.Critical.initial]
  exact (stepInputK_initial _ _ _ _ _ _ _).symm

def vac (a : ℕ) [NeZero a] := (portion A J y a 0).total

lemma vac_ne : vac A J y a ≠ 0 := Slice.total_ne _

lemma total_eq (φ : Sm) : (portion A J y a φ).total = vac A J y a := by
  simp only [vac,Slice.total,Slice.vac,portion]

variable [NeZero P.L] {K : Activities (a*P.L)} {γ : Measure Sm}

lemma update_support (γ : Measure Sm) (hk : Supported K) :
    Supported (update A J y γ K) := by
  intro X hx
  funext φ
  refine Slice.output_supported _ _ (by exact_mod_cast P.L1) ?_ X hx
  intro Y hy
  funext ζ
  rw [inNoise,hk Y hy]; rfl

theorem update_uniform (hv : GoodLaw A J a γ) (ha : 29 ≤ a) (room : Room A)
    (hy : A.S.rg.size y ≤ 1) (hk : Uniform A K) (he : Aligned A y J.D.cov.C K) :
    Uniform A (update A J y γ K) := by
  let k := jetCost A.S.rg.h P.κ K
  let d := D.center P.L ε
  let cost := stepCost a P.L (fibreLoss P.L) (pCost A) (diskRate (diskRadius A)) k
  have hs := hk.2.1
  have hb := hk.2.2.2.2
  have hd := A.S.pos
  have hr : 0 ≤ diskRate (diskRadius A) := by
    have := zero_lt_one.trans room.disk
    unfold diskRate; positivity
  have ht : 0 ≤ shortBudget P d := by
    have := P.Ap
    have := P.Cp
    unfold shortBudget latticeBase d; positivity
  have hz := small A J y (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos)) hy room hk he
  have hu : RootBound (latticeBase d) cost (nextBudget P d) :=
    Volume.step_sum (by omega) P.odd P.L180 (Volume.fibreLoss_one _) (Volume.pCost_pos A).le hr
      (Volume.reserve_one _) room.gap (Volume.jetCost_supported hs _ _) hb (by norm_num) ht hz
      (show 27*nextBudget P d ≤ 1 by have h : nextBudget P d ≤ 1/54 := room.sum; linarith)
  have hj (X) : JetBd A.S.rg.h P.κ X (update A J y γ K X) (cost X) :=
    step_jet A J y ha (A.S.rg.input_adm A.budget.box hy) hv.1 hv.2.2.1 room.small room.disk
      hk.1 hk.2.2.2.1 hb.nonneg X
  refine ⟨update_local A J y hv.1 hk.1,update_support A J y γ hs,update_real A J y hv.1 hk.2.2.1,
    fun X => (hj X).sharpen,hu.replace (by unfold latticeBase; positivity)
      (fun _ => ENNReal.toReal_nonneg) (fun X => ?_) room.sum⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj X).cost).trans_eq
    (ENNReal.toReal_ofReal (hu.nonneg X))

theorem advance_valid (hv : Available P ε) (room : Room A) (hy : A.S.rg.size y ≤ 1)
    {U : Family} (hu : valid A y J.D.C U) :
    valid A (J.flow.f y) J.D.Cp (advance A J y U) := by
  intro a _ ha
  have h := law_good A J hv (by omega : 3 ≤ a)
  obtain ⟨hk,he⟩ := hu (a*P.L) (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))
  exact ⟨update_uniform A J y h ha room hy hk he,
    aligned_step A J y ha (A.S.rg.input_adm A.budget.box hy) h.1 h.2.1 _ he⟩

omit [NeZero a] [NeZero P.L] in
lemma fine_eq (φ ζ : Sm) :
    (fun i => (portion A J y a φ).fine i ζ) =
      onSite A y (J.D.cov.C 0) (down P.L ε φ+ζ) := by
  funext i
  exact add_sub_cancel _ _

lemma admit_gas (hl : GoodLaw A J a γ) (hy : A.S.rg.size y ≤ 1)
    (hk : Uniform A K) {φ : Sm} (hp : φ ∈ DCutoff.periodicSet a) :
    (portion A J y a φ).Admissible γ (inNoise (L := P.L) ε φ K) := by
  have := hl.1.1
  have h := (Uniform.control A hk).unweighted (A := A) (r := fun _ => 1) (fun _ => le_rfl)
  exact admissible A J y hl hy hp ⟨fun _ => zero_le_one,fun _ => integrable_const _⟩
    h.bound h.localize

theorem gas_step (hl : GoodLaw A J a γ) (ha : 29 ≤ a) (hy : A.S.rg.size y ≤ 1)
    (hk : Uniform A K) {φ : Sm} (hp : φ ∈ DCutoff.periodicSet a) :
    let F := fun ζ => gas A y (J.D.cov.C 0) K (down P.L ε φ + ζ)
    Integrable F γ ∧ (∫ ζ, F ζ ∂γ) =
      vac A J y a * gas A (J.flow.f y) (J.D.cov.Cp 0) (update A J y γ K) φ := by
  intro F
  have E := periodic_fluct P.odd.pos (by omega : 3 ≤ a) hl.1
  have h := admit_gas A J y hl hy hk hp
  have hF : F = Volume.Z (portion A J y a φ).fine (inNoise (L := P.L) ε φ K) := by
    funext ζ
    rw [Volume.Z_eval,fine_eq]
    rfl
  rw [hF]
  refine ⟨Mesh.Quotient.integrable_slice E h,?_⟩
  have hu := Mesh.Quotient.step (by exact_mod_cast P.L1) E (p_local A J y φ) h
  rw [total_eq,coarse A J y ha (A.S.rg.input_adm A.budget.box hy) φ hp] at hu
  exact hu

end
end ConformalQFT.Lattice.Bridge
