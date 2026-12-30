import ConformalPhi4.TheoremDContraction

/-! §2.3. Critical tuning for the autonomous band. -/
open Set Filter Topology
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

/-- One fixed shell used at all depths. -/
structure Dynamics (D : DCutoff) (P : Plan N) (ε : ℝ) where
  S : D.Scale P ε
  J : S.rg.Shell
  gamma : (J.D.Γ : E3 → ℝ) = fun x => D.P (scalingDimension ε) (P.L:ℝ)⁻¹ 1 (euclid x)
  wick : (J.D.C : E3 → ℝ) = fun x => D.P (scalingDimension ε) 0 1 (euclid x)
  next : J.D.Cp = J.D.C
  coef : J.av = D.refA P.L ε
  small : Small P.L ε (max (4*P.K) P.C) P.C

namespace Dynamics
variable (A : D.Dynamics P ε)

theorem budget : A.S.rg.Budget A.J.av P.cap P.K P.C := by
  rw [A.coef]; exact A.S.budget

theorem bk : BK (fun _ => A.J.flow) P.L ε P.K P.C P.cw := by
  apply RG.concreteBK (fun _ => A.J) A.budget
  intro k
  rw [sub_self,abs_zero]
  exact mul_nonneg A.S.scales.Dn (A.S.rg.decay_unit k).1

def start (g m : ℝ) : A.S.rg.Point := (g - D.center P.L ε,m,0,0)
def path (g m : ℝ) (k : ℕ) := A.J.flow.f^[k] (A.start g m)

def stays (u : A.S.rg.Point) := ∀ k, A.S.rg.size (A.J.flow.f^[k] u) ≤ 1/4

theorem contraction {u v : A.S.rg.Point} (hu : A.stays u) (hv : A.stays v) (k : ℕ) :
    A.S.rg.size (A.J.flow.f^[k] u - A.J.flow.f^[k] v) ≤
      (1-ε)^k * A.S.rg.size (u-v) :=
  A.J.autonomous_contraction A.budget A.small hu hv k

/-- Compare any later tail with any other orbit, uniformly in the extra depth. -/
theorem tail {u v : A.S.rg.Point} (hu : A.stays u) (hv : A.stays v) (k n : ℕ) :
    A.S.rg.size (A.J.flow.f^[k+n] u - A.J.flow.f^[k] v) ≤ (1-ε)^k * (1/2) := by
  have ht : A.stays (A.J.flow.f^[n] u) := fun j => by rw [← Function.iterate_add_apply]; exact hu _
  rw [Function.iterate_add_apply]
  exact (A.contraction ht hv k).trans (mul_le_mul_of_nonneg_left
    (A.S.rg.size_sub (hv 0) (hu n)) (pow_nonneg (by linarith [A.small.half]) _))

def Critical (g m : ℝ) : Prop :=
  A.stays (A.start g m) ∧ (∀ k, |(A.path g m k).1| ≤ 1/16 * A.S.rg.a) ∧
    (∀ k, |(A.path g m k).2.1| ≤ P.C * ε^(2:ℝ)) ∧
    ∀ m', A.stays (A.start g m') → m' = m

theorem tune (g : ℝ) (hg : |g - D.center P.L ε| ≤ 1/32 * A.S.rg.a) :
    ∃ m, A.Critical g m := by
  have he (m : ℝ) : NonAuto.orb (fun _ => A.J.flow.f) (g - D.center P.L ε,m,0,0) =
      A.path g m := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [NonAuto.orb,ih]; unfold path; rw [Function.iterate_succ_apply']
  have h := lemma_14_3_a A.bk P.large A.S.small.orb hg
  obtain ⟨m,hm,hgk,hmk,hu⟩ := h
  refine ⟨m,?_,?_,?_,fun m' hm' => hu m' ?_⟩
  · change ∀ k, A.S.rg.size (A.path g m k) ≤ 1/4
    rw [← he]; exact hm
  · rw [← he]; exact hgk
  · rw [← he]; exact hmk
  · change ∀ k, A.S.rg.size (A.path g m' k) ≤ 1/4 at hm'
    rw [← he] at hm'; exact hm'

theorem interval :
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) := by
  classical
  let d := 1/32 * A.S.rg.a
  have hd : 0 < d := mul_pos (by norm_num) A.S.rg.ap
  let b := D.center P.L ε
  have hb : d < b := by
    change 1/32 * A.S.rg.a < A.S.rg.gbar
    linarith [A.budget.box.quartic,A.S.rg.gp]
  have h (g) (hg : g ∈ Ioo (b-d) (b+d)) : ∃ m, A.Critical g m :=
    A.tune g (show |g-b| ≤ d from abs_le.mpr ⟨by linarith [hg.1],by linarith [hg.2]⟩)
  let μc := fun g => if hg : g ∈ Ioo (b-d) (b+d) then (h g hg).choose else 0
  refine ⟨b-d,b+d,μc,by linarith,by linarith,fun g hg => ?_⟩
  rw [show μc g = _ from dif_pos hg]
  exact (h g hg).choose_spec

variable {A} {g m : ℝ}

theorem Critical.adm (h : A.Critical g m) (k : ℕ) :
    A.S.rg.Adm (A.S.rg.input (A.path g m k)) :=
  A.S.rg.input_adm A.budget.box ((h.1 k).trans (by norm_num))

theorem Critical.step (h : A.Critical g m) (k : ℕ) :
    A.S.rg.input (A.path g m (k+1)) =
      { A.J.out (A.path g m k) with
        R := relabelRemainder P.L 0 1 (A.J.out (A.path g m k)).R } := by
  rw [path,Function.iterate_succ_apply']
  exact A.J.flow_eq (h.adm k)

theorem Critical.initial (A : D.Dynamics P ε) (g m : ℝ) :
    A.S.rg.input (A.path g m 0) = ⟨g,m,0,fun _ _ => 0⟩ := by
  have hw : toWeighted (A.path g m 0).2.2.2.val = 0 := by
    apply weighted_ext; rw [toWeighted_data]; rfl
  unfold RG.input
  rw [hw,← Complex.ofReal_add]
  change StepInput.mk (↑(D.center P.L ε + (g-D.center P.L ε))) _ _ _ = _
  rw [add_sub_cancel]; rfl

end Dynamics

theorem Uniform.dynamics (hu : D.Uniform N) (P : Plan N) :
    ∀ᶠ ε in 𝓝[>] 0, Nonempty (D.Dynamics P ε) := by
  obtain ⟨e,he,h⟩ := exists_small P.L (max (4*P.K) P.C) P.C P.L1.le
  filter_upwards [P.eventually_small,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he)]
    with ε hε ht
  let S : D.Scale P ε := ⟨hu,hε⟩
  obtain ⟨J,hΓ,hC,hCp,hj⟩ := S.shell
  exact ⟨⟨S,J,hΓ,hC,hCp,hj,h ε hε.range.1 ht⟩⟩

/-- All parameters through the critical mass are chosen in the order of Theorem D.
The same autonomous trajectory supplies the bare mass for every N,m,q. -/
theorem criticalFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ) (L₀ : ℕ), 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧ ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
        P.A*ε ≤ 1 ∧ ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
          0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
            ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) L n m q ν := by
  obtain ⟨ρ,N,hu⟩ := uniform hD
  obtain ⟨_,_,hp⟩ := ward_plans_weights 10 H N
  obtain ⟨l,hl⟩ := eventually_atTop.mp hp
  refine ⟨ρ,N,max l 3,le_max_right _ _,fun L hL ho => ?_⟩
  obtain ⟨P,hPL,h₁₀,h₁₄,_⟩ := hl L ((le_max_left _ _).trans hL) ho
  obtain ⟨e,he,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hu.dynamics P)
  have hA := P.Ap
  refine ⟨P,hPL,h₁₀,h₁₄,min e (1/P.A),lt_min he (by positivity),fun ε hε => ?_⟩
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hε.2
  refine ⟨by rw [mul_comm]; exact (le_div_iff₀ hA).mp he₂,?_⟩
  obtain ⟨A⟩ : Nonempty (D.Dynamics P ε) := h ⟨hε.1,he₁⟩
  obtain ⟨g₁,g₂,μc,h₁,h₂,hc⟩ := A.interval
  exact ⟨A,g₁,g₂,μc,h₁,h₂,fun g hg => ⟨hc g hg,
    D.existsUnique_cut _ ho.pos (h₁.trans hg.1) _⟩⟩

end
end ConformalPhi4.Flow.FC.DCutoff
