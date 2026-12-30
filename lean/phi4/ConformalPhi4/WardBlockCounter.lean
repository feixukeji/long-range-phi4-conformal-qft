import ConformalPhi4.WardBlockVacuum

/-! Analyticity of the coefficients of the counterterm on the
physical input line, before summing the torus labels. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
variable {p : A.S.rg.Point} (hp : A.S.rg.Adm (A.S.rg.input p)) {φ : Sm}
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (hc : A.Critical g m) (k : ℕ) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
    (hX : IsPoly P.L 0 X)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
local notation "R" => restrictSmooth A.S.rg.σ A.S.rg.hσ X

include hX in
lemma rem_integrable (u : A.S.rg.Input) (hu : A.S.rg.Adm u) (ψ : VX) :
    Integrable (fun ζ => u.R X (R ζ + ψ)) A.J.M.P := by
  obtain ⟨K,hK⟩ := hu.regular X hX
  have hf := le_polymerNorm P.odd.pos le_rfl hX (fun Y => fieldNorm A.S.rg.h P.κ (u.R Y))
  have ht := le_polymerNorm P.odd.pos le_rfl hX (fun Y => zeroFieldNorm A.S.rg.t (u.R Y))
  rw [← hK] at hf ht ⊢
  exact (A.local_est.taylorFluctuation 0 X hX K (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht.trans hu.zeroActivity),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf.trans hu.activity))⟩)).1 ψ

include hc hx hX in
lemma averaged_line (z : ℂ) (ψ : VX) :
    averagedR A.J.M.P R ((diskInput A g m k x z).R X) ψ =
      (1-z)*averagedR A.J.M.P R ((diskInput A g m k x 0).R X) ψ +
        z*averagedR A.J.M.P R ((diskInput A g m k x 1).R X) ψ := by
  have h (c : ℂ) (h : ‖c‖ ≤ 2) :=
    rem_integrable (A := A) hX _ (disk_adm hc hx h k) ψ
  unfold averagedR
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((h 0 (by simp)).const_mul _) ((h 1 (by simp)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [diskInput,RG.line,affineInput]
  ring

include hc hx hX in
lemma rem_jet_entire (j : ℕ) (hj : j ≤ 9) (ψ : VX) :
    Differentiable ℂ (fun z => iteratedDeriv j (fun t : ℝ =>
      averagedR A.J.M.P R ((diskInput A g m k x z).R X) (t • ψ)) 0) := by
  let f := fun (z : ℂ) (t : ℝ) => averagedR A.J.M.P R ((diskInput A g m k x z).R X) (t • ψ)
  have hh (z : ℂ) (hz : ‖z‖ ≤ 2) : ContDiffAt ℝ j (f z) 0 := by
    have ht := Mirror.avg_smooth A.local_est P.odd.pos (disk_adm hc hx hz k) hX
    exact ((ht.comp (contDiff_id.smul contDiff_const)).of_le (by exact_mod_cast hj)).contDiffAt
  have hu (z : ℂ) : f z = fun t => (1-z)*f 0 t + z*f 1 t :=
    funext fun _ => averaged_line hc k hx hX z _
  have he (z : ℂ) : iteratedDeriv j (f z) 0 =
      (1-z)*iteratedDeriv j (f 0) 0 + z*iteratedDeriv j (f 1) 0 := by
    conv_lhs => rw [hu z]
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul (hh _ (by simp)))
      (contDiffAt_const.mul (hh _ (by simp))),iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  change Differentiable ℂ (fun z => iteratedDeriv j (f z) 0)
  rw [funext he]; fun_prop

lemma coeff_entire {g m a b c : ℂ → ℂ} {v : ℂ → Fin 3 → ℂ}
    (n : ℕ) (t : ℝ) (hg : Differentiable ℂ g) (hm : Differentiable ℂ m)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hc : Differentiable ℂ c)
    (hv : ∀ i, Differentiable ℂ (fun z => v z i)) (i : Fin 6) :
    Differentiable ℂ (fun z => remainderCoefficients n (g z) (m z) t (a z) (b z) (c z) (v z) i) := by
  fin_cases i <;> simp [remainderCoefficients] <;> fun_prop

include hc hx hX in
theorem step_coef_entire (i : Fin 6) :
    Differentiable ℂ (fun z => stepRCoef P.L ε A.J.D.cov A.J.M.P
      (diskInput A g m k x z) X i) := by
  unfold stepRCoef extractR
  dsimp only
  refine coeff_entire _ _ ?_ ?_ (rem_jet_entire hc k hx hX 0 (by decide) _)
    (rem_jet_entire hc k hx hX 2 (by decide) _) (rem_jet_entire hc k hx hX 4 (by decide) _) ?_ i
  · simp only [diskInput,RG.line,affineInput]; fun_prop
  · simp only [diskInput,RG.line,affineInput]; fun_prop
  intro j
  exact (((rem_jet_entire hc k hx hX 2 (by decide) _).sub
    (rem_jet_entire hc k hx hX 2 (by decide) _)).sub
    (rem_jet_entire hc k hx hX 2 (by decide) _)).div_const _

include hc hx in
theorem counter_zero_entire (W : Finset Blk) (i : Blk) :
    Differentiable ℂ (fun z => stepF₀ P.L ε A.J.D.cov A.J.M.P (diskInput A g m k x z) W i) := by
  unfold stepF₀ extractF₀
  refine Differentiable.add ?_ (Differentiable.fun_sum fun Y hY =>
    Differentiable.fun_sum fun _ _ => ?_)
  · simp only [diskInput,RG.line,affineInput]; fun_prop
  have ht := step_coef_entire hc k hx (mem_filter.mp hY).2.1
  unfold wickConstant
  exact ((ht 5).add ((ht 1).const_mul _)).add ((ht 0).const_mul _)

end
end ConformalPhi4.Volume
