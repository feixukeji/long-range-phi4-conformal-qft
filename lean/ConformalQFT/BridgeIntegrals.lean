import ConformalQFT.BridgeGas
import ConformalQFT.BridgeLaw
import ConformalQFT.BridgeProbe
import ConformalQFT.BridgeStepLocal

/-! The periodic regulator and absolute integrability of products for
the three possible shells. No constant here depends on the length of
the trajectory. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Pol Adj Local Supported Growth Controlled reg Mode
  parent lower rep localRing down Slice HasPowers NoiseBound NoiseLocal inNoise)
open DCutoff (periodicSet)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Dg RG.Shell.step Volume.fibreLoss
local instance (priority := high) intEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε) {a : ℕ} [NeZero a] [NeZero P.L]
    (J : A.S.rg.Shell) (y : A.S.rg.Point) {γ : Measure Sm}

def Available (P : Plan N) (ε : ℝ) :=
  ∀ (D : CovarianceData N.K₁ 6 P.L ε) (_ : FluctuationLaw D),
  ∀ {a : ℕ} [NeZero a] [NeZero P.L], 3 ≤ a → ∀ {γ : Measure Sm},
    Periodic D.Γ ((a:ℝ)*P.L) γ →
    Integrals (P := P) (ε := ε) a γ P.κ P.κ' ∧ Integrals (P := P) (ε := ε) a γ (3*P.κ) (3*P.κ')

omit [NeZero P.L] in
theorem available (h₁ : Volume.Boosted P 27) (h₂ : Volume.Boosted P 81) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Available P e := by
  obtain ⟨_,_,_,e,he,h⟩ := h₁
  obtain ⟨_,_,_,e',he',h'⟩ := h₂
  filter_upwards [Ioc_mem_nhdsGT he,Ioc_mem_nhdsGT he'] with ε hε hε' d M a _ _ ha γ hγ
  let b := P.A*ε
  have hb : b ∈ Set.Ioc 0 (P.A*ε) := ⟨mul_pos P.Ap hε.1,le_rfl⟩
  have hr := h' ε hε' b hb d M
  rw [show 81*P.κ = 27*(3*P.κ) by ring,show 81*P.κ' = 27*(3*P.κ') by ring] at hr
  exact ⟨periodic_regulator M P.odd ha hγ (h ε hε b hb d M),
    periodic_regulator M P.odd ha hγ hr⟩

def GoodLaw (a : ℕ) [NeZero a] (γ : Measure Sm) :=
  Periodic J.D.Γ ((a:ℝ)*P.L) γ ∧ Lifts A J a γ ∧
    Integrals (P := P) (ε := ε) a γ P.κ P.κ' ∧ Integrals (P := P) (ε := ε) a γ (3*P.κ) (3*P.κ')

lemma good_law (hv : Available P ε) (ha : 3 ≤ a) :
    ∃ γ, GoodLaw A J a γ := by
  obtain ⟨γ,hγ⟩ := periodic_exists J.M P.odd.pos ha
  exact ⟨γ,hγ,fun _ _ hx => periodic_lift J.M P.odd.pos ha hγ hx,
    hv J.D J.M ha hγ⟩

omit [NeZero P.L] in
lemma Uniform.control {K : Activities a} (h : Uniform A K) : Controlled (2*P.κ) K := by
  have hc : Controlled P.κ K :=
    ⟨h.1,fun X => (h.2.2.2.1 X).growth (Volume.h_pos A).le ENNReal.toReal_nonneg⟩
  exact hc.mono (by linarith [P.κp])

omit [NeZero P.L] in
lemma quartic_pos (hy : A.S.rg.size y ≤ 1) : 0 < A.S.rg.gbar + y.1 := by
  have h := (A.S.rg.quartic_size A.budget.box hy).1
  linarith [(abs_le.mp h).1,A.budget.box.quartic,A.S.rg.gp]

lemma reg_int (hγ : GoodLaw A J a γ) {φ : Sm} (hp : φ ∈ periodicSet a)
    (X : Finset (Volume.Site (a*P.L))) :
    Integrable (fun ζ => reg (3*P.κ) X (down P.L ε φ + ζ)) γ := by
  have h := hγ.2.2.2 .large (down P.L ε φ) X
  refine h.1.congr ?_
  filter_upwards [hγ.1.2.2.2.2] with ζ hz
  have hu : ζ ∈ periodicSet (↑(a*P.L):ℝ) := by rwa [Nat.cast_mul]
  have ht := Volume.down_add_periodic hp hu ε
  simp only [Mode.reg,add_comm ζ]
  exact prod_congr rfl fun i _ => Volume.G_periodic ht (Volume.residue_lower Volume.reduce_rep i) _

omit [NeZero a] [NeZero P.L] in
lemma p_bound (hy : A.S.rg.size y ≤ 1) (φ : Sm) (i : Volume.Site (a*P.L)) :
    ∃ B : ℝ, ∀ ζ, ‖(portion A J y a φ).p i ζ‖ ≤ B := by
  obtain ⟨b,hh⟩ := Volume.bare_bound (quartic_pos A y hy) y.2.1 (J.D.cov.C 0) i
  exact ⟨b+‖(portion A J y a φ).v i‖,fun ζ => (norm_sub_le ..).trans
    (add_le_add (hh (down P.L ε φ + ζ)) le_rfl)⟩

theorem admissible (hγ : GoodLaw A J a γ) (hy : A.S.rg.size y ≤ 1) {φ : Sm}
    (hp : φ ∈ periodicSet a) {r : Sm → ℝ} (hr : HasPowers γ r)
    {K : Sm → Activities (a*P.L)} (hk : NoiseBound a A r K) (hl : NoiseLocal a P.L K) :
    (portion A J y a φ).Admissible γ (K φ) := by
  refine ⟨hl φ,fun S hS I _ => ?_⟩
  obtain ⟨b,hb,hk'⟩ := hk.product S (Extraction.mem_fams.mp hS).2.2
  choose c hc using p_bound A J y hy φ (a := a)
  let v := fun ζ => reg P.κ (Polymer.U S) (down P.L ε φ + ζ)
  let u := fun ζ => r ζ ^ S.card
  have hv (ζ) (n : ℕ) : v ζ ^ n =
      reg (n*P.κ) (Polymer.U S) (down P.L ε φ + ζ) := Volume.reg_pow ..
  have hi : Integrable (fun ζ => u ζ ^ 3) γ := by simp only [u,← pow_mul]; exact hr.2 _
  have hi' : Integrable (fun ζ => v ζ ^ 3) γ := by
    simp only [hv,Nat.cast_ofNat]; exact reg_int A J hγ hp _
  let d := ∏ i ∈ I, c i
  have hd : 0 ≤ d := prod_nonneg fun i _ => (norm_nonneg _).trans (hc i 0)
  have hm : Measurable ((∏ Y ∈ S, K φ Y) * ∏ i ∈ I, (portion A J y a φ).p i) := by
    change Measurable fun ζ => ((∏ Y ∈ S, K φ Y) * ∏ i ∈ I, (portion A J y a φ).p i) ζ
    simp only [Pi.mul_apply,Finset.prod_apply]
    exact (Finset.measurable_prod S fun Y _ => Volume.local_meas (hl φ Y)).mul
      (Finset.measurable_prod I fun i _ => Volume.local_meas (p_local A J y φ i))
  refine ((hi.add hi').const_mul (b*d)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hγ.1.2.2.2.2] with ζ hz
  rw [← Nat.cast_mul] at hz
  have hi₁ := hk' φ hp ζ hz
  have hi₂ : ‖(∏ i ∈ I, (portion A J y a φ).p i) ζ‖ ≤ d := by
    rw [Finset.prod_apply,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hc i ζ)
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hi₁ hi₂ (norm_nonneg _) ((norm_nonneg _).trans hi₁)).trans ?_
  rw [show reg (2*P.κ) (Polymer.U S) (down P.L ε φ + ζ) = v ζ ^ 2 by rw [hv,Nat.cast_ofNat],
    mul_assoc b,mul_right_comm b]
  exact mul_le_mul_of_nonneg_left (Volume.cubic_bound (pow_nonneg (hr.1 ζ) _)
    (Volume.reg_pos ..).le) (mul_nonneg hb hd)

end
end ConformalQFT.Lattice.Bridge
