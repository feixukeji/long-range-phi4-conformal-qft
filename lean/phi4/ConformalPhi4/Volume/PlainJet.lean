import ConformalPhi4.Volume.PeriodicJet
import ConformalPhi4.Volume.TerminalLimit

/-! Autonomous two-jets in finite windows. The weights and radii
are those used by the periodic terminal gas. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Jet Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {f : Sm} {Λ X Y : Finset Blk}

def plainPath (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Sm) (Y : Finset Blk) (t : ℝ) :=
  (evalData A (A.bulkInput g m n) Y (t • f)).re

def plainLine (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Sm) (Λ : Finset Blk) :=
  lineRatio (Tch P.L) Λ (vPath A g m n f) (plainPath A g m n f)

lemma real_jet {F : ℝ → ℂ} (hf : ContDiff ℝ 9 F) :
    let g := fun t => ((F t).re : ℂ)
    D2at g 0 ∧ Jet.J g 0 ≤ JetN.Jn 9 F 0 := by
  intro u
  let T := Complex.ofRealCLM.comp Complex.reCLM
  have hu : ContDiff ℝ 9 u := T.contDiff.comp hf
  refine ⟨smooth_two hu,(J_two_le u 0).trans (sum_le_sum fun i hi =>
    div_le_div_of_nonneg_right ?_ (by positivity))⟩
  have hj : i ≤ 9 := by have := mem_range.mp hi; omega
  change ‖iteratedDeriv i (T ∘ F) 0‖ ≤ _
  rw [iteratedDeriv_eq_iteratedFDeriv,T.iteratedFDeriv_comp_left hf.contDiffAt
    (by exact_mod_cast hj),iteratedDeriv_eq_iteratedFDeriv]
  exact (Complex.norm_real _).trans_le ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _))

lemma plain_off (hc : A.Critical g m) (n : ℕ) (f : Sm) (Y : Finset Blk) (hy : ¬ Cluster.Conn (Tch P.L) Y) :
    ∀ t, plainPath A g m n f Y t = 0 := by
  intro t
  have hh := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g m n) (hc.adm n).support
  unfold plainPath evalData Dynamics.bulkInput
  erw [hh Y (fun h => hy h.1)]
  rfl

lemma plain_jet (hc : A.Critical g m) (n : ℕ) (hf : ∀ b : Grid, C2 b f ≤ A.S.rg.t)
    (Y : Finset Blk) :
    let u := fun t => (plainPath A g m n f Y t:ℂ)
    D2at u 0 ∧ ENNReal.ofReal (Jet.J u 0) ≤ zeroFieldNorm A.S.rg.t (A.bulkInput g m n Y) := by
  intro u
  let K := A.bulkInput g m n Y
  let v := restrictSmooth A.S.rg.σ A.S.rg.hσ Y f
  have hk : ContDiff ℝ 9 K := by
    obtain ⟨k,he⟩ := regular_bulk hc n Y; unfold K; rw [← he]; exact k.smooth
  have hv : directionNorm _ _ _ v ≤ A.S.rg.t :=
    directionNorm_restrict_le f (t_pos A).le (fun l _ => hf l.pos)
  have h := real_jet (F := fun t : ℝ => K (t • v)) (hk.comp (contDiff_id.smul contDiff_const))
  have he : u = fun t : ℝ => ((K (t • v)).re:ℂ) := by
    funext t; simp only [u,plainPath,evalData,map_smul]; rfl
  rw [he]
  refine ⟨h.1,(ENNReal.ofReal_le_ofReal h.2).trans ?_⟩
  have hb := diagonalJet_le_activityJet _ (t_pos A) hk 0 v hv (n := 9) le_rfl
  simp only [zero_add] at hb
  exact hb

theorem plain_gas_jet (room : JetRoom A) (hc : A.Critical g m) (n : ℕ)
    (hf : ∀ b : Grid, C2 b f ≤ A.S.rg.t) (hΛ : ∀ x ∈ Λ, x.lev = 0) :
    JetGas (Tch P.L) Λ (vPath A g m n f) (plainPath A g m n f) (vConstant P*ε) (endCost P ε) := by
  refine gas_jet_of_sum room (tch_refl P.odd.pos) (fun _ _ => tch_symm)
    (uniform_degree P.odd.pos hΛ) (fun l => vPath_jet hc n (hf _)) (plain_off hc n f)
    (fun Y => (plain_jet hc n hf Y).1) ?_
  let b := fun Y => Jet.J (fun t => (plainPath A g m n f Y t:ℂ)) 0
  have hb (Y) : 0 ≤ b Y := J_nonneg ..
  have hn (Y) (hy : ¬ Cluster.Conn (Tch P.L) Y) : b Y = 0 := by
    simp only [b,plain_off hc n f Y hy,Complex.ofReal_zero,J_const,norm_zero]
  intro x hx
  have hm : polymerNorm P.L 0 0 (fun Y => ENNReal.ofReal |b Y|) ≤ ENNReal.ofReal (endCost P ε) := by
    have h := (hc.input_bounds room.small n).2
    refine (polymerNorm_mono_poly (v := fun Y => zeroFieldNorm A.S.rg.t (A.bulkInput g m n Y))
      (fun Y _ => ?_)).trans (h.trans ?_)
    · rw [abs_of_nonneg (hb Y)]
      exact (plain_jet hc n hf Y).2
    have hd := A.S.pos
    have hp := P.Ap
    have hq := P.Cp
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz : (D.center P.L ε)^(11/4-ηB) ≤ (D.center P.L ε)^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hd (A.S.range.2.trans room.small) (by norm_num [ηB])
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hp.le)).trans ?_
    rw [← add_mul,endCost,bulkConstant,mul_assoc,← mul_pow]
    have hu := A.S.range.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      zero_le_one : P.A ≤ 1+P.A) A.S.small.range.1.le)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (pow_le_pow_left₀ hd.le hu _)
      (by positivity) (by unfold coeff; positivity)
  simpa only [abs_of_nonneg (hb _)] using finite_pinned (endCost_nonneg P ε) hm hΛ hn hx

end
end ConformalPhi4.Volume
