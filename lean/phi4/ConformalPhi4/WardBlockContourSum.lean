import ConformalPhi4.WardBlockContour

/-! Choose one direction per support, then integrate the finite sum.
This avoids measurability of a supremum over uncountably many fields. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
open Real
namespace DiscJet
variable {h κ b : ℝ} {Y : Finset (Site a)}
    {G : ℂ → Sm → ℂ} {u : Sm → ℂ} {k : ℝ → ℝ}

local instance (priority := high) jetSumEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
lemma choose_line (hh : 0 ≤ h) (hk : 0 ≤ κ) (hb : 0 ≤ b)
    (hG : ∀ ψ ∈ periodicSet a, DifferentiableOn ℂ (fun z => G z ψ) (Metric.closedBall 0 1))
    (hj : ∀ θ, JetBd h κ Y (G (circleMap 0 1 θ)) (k θ)) (hl : ∀ θ, k θ ≤ b)
    (he : ∀ ψ ∈ periodicSet a, u ψ = deriv (fun z => G z ψ) 0) :
    ∃ w : ℝ → ℝ, Integrable w angular ∧ (∀ θ, 0 ≤ w θ ∧ w θ ≤ k θ) ∧
      JetBd h κ Y u (2*((2*π)⁻¹ * ∫ θ, w θ ∂angular)) := by
  let q (φ f : Sm) := Jn 9 (along u φ f) 0 / reg κ Y φ
  have H (φ) (hp : φ ∈ periodicSet a) (f) (hf : Direction h Y f) :
      ContDiff ℝ 9 (along u φ f) ∧ Integrable (cost G κ Y φ f) angular ∧
        q φ f ≤ (2*π)⁻¹ * ∫ θ, cost G κ Y φ f θ ∂angular := by
    have h := line (G := G) hG hk hb (fun θ => (hj θ).mono (hl θ)) hp hf
    have e : along u φ f = along (fun ψ => deriv (fun z => G z ψ) 0) φ f :=
      funext fun t => he _ (hf.line hp t)
    unfold q
    rw [e]; exact h
  have HW (φ) (hp : φ ∈ periodicSet a) (f) (hf : Direction h Y f) (θ) :
      0 ≤ cost G κ Y φ f θ ∧ cost G κ Y φ f θ ≤ k θ :=
    ⟨div_nonneg (Jn_nonneg ..) (reg_pos ..).le,
      (div_le_iff₀ (reg_pos ..)).mpr (hj θ φ hp f hf).2⟩
  have HL (φ) (hp : φ ∈ periodicSet a) (f) (hf : Direction h Y f) : q φ f ≤ b := by
    have h := (H _ hp _ hf).2
    refine h.2.trans ((mul_le_mul_of_nonneg_left (integral_mono h.1 (integrable_const b)
      (fun θ => (HW _ hp _ hf θ).2.trans (hl θ))) (by positivity)).trans_eq ?_)
    rw [integral_const,smul_eq_mul,angular,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity),inv_mul_cancel_left₀ (by positivity)]
  have hu : JetBd h κ Y u b := fun φ hp f hf =>
    ⟨(H _ hp _ hf).1,(div_le_iff₀ (reg_pos ..)).mp (HL _ hp _ hf)⟩
  let d := (hCost h κ Y u).toReal
  obtain ⟨φ,hφ,f,hf,hq⟩ : ∃ φ ∈ periodicSet a, ∃ f, Direction h Y f ∧ d ≤ 2*q φ f := by
    by_contra! hn
    have h0 := hn _ (periodic_zero a) _ (Direction.zero hh Y)
    have hq : 0 ≤ q 0 0 := div_nonneg (Jn_nonneg ..) (reg_pos ..).le
    have hd : 0 < d := by linarith
    have hu' : JetBd h κ Y u (d/2) := fun φ hp f hf =>
      ⟨(H _ hp _ hf).1,(div_le_iff₀ (reg_pos ..)).mp (show q φ f ≤ d/2 by linarith [hn _ hp _ hf])⟩
    have hv : d ≤ d/2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu'.cost).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    linarith
  have hs := (H _ hφ _ hf).2
  exact ⟨_,hs.1,HW _ hφ _ hf,hu.sharpen.mono (hq.trans (mul_le_mul_of_nonneg_left hs.2
    (by norm_num)))⟩

theorem rooted {v : Activities a} {G : ℂ → Activities a} {k : ℝ → Pol a ℝ}
    (hb : 0 ≤ b) (hr : ∀ θ, RootBound ((P.L:ℝ)^5) (k θ) b)
    (hG : ∀ Y ψ, ψ ∈ periodicSet a →
      DifferentiableOn ℂ (fun z => G z Y ψ) (Metric.closedBall 0 1))
    (hj : ∀ θ Y, JetBd A.S.rg.h P.κ Y (G (circleMap 0 1 θ) Y) (k θ Y))
    (he : ∀ Y ψ, ψ ∈ periodicSet a → v Y ψ = deriv (fun z => G z Y ψ) 0)
    (hl : Local v) (hs : Supported v) :
    NormBound A P.κ v (2*b) := by
  have ex (Y : Finset (Site a)) : ∃ w : ℝ → ℝ, Integrable w angular ∧
      (∀ θ, 0 ≤ w θ ∧ w θ ≤ k θ Y) ∧
      JetBd A.S.rg.h P.κ Y (v Y) (2*((2*π)⁻¹ * ∫ θ, w θ ∂angular)) := by
    by_cases hy : Conn Adj Y
    swap
    · rw [hs _ hy]
      exact ⟨_,integrable_const 0,fun θ => ⟨le_rfl,(hr θ).nonneg _⟩,
        (JetBd.zero _ _ _).mono (by simp)⟩
    refine choose_line (G := fun z => G z Y) (h_pos A).le P.κp.le hb (hG Y)
      (fun θ => hj θ Y) (fun θ => ?_) (he Y)
    obtain ⟨i,hi⟩ := hy.1
    have ht := (hr θ).weaken zero_le_one (one_le_pow₀ P.L1.le)
    have hu := (single_le_sum (f := fun X => (1:ℝ)^X.card * k θ X)
      (fun _ _ => mul_nonneg (by positivity) ((hr θ).nonneg _))
      (show Y ∈ univ.powerset.filter (fun X => i ∈ X) from
        mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hi⟩)).trans (ht.bound i)
    simpa only [one_pow,one_mul] using hu
  choose w hi hle hj' using ex
  let t := fun Y => 2*((2*π)⁻¹ * ∫ θ, w Y θ ∂angular)
  refine seed_norm hl hs (k := t) ⟨fun Y => mul_nonneg (by norm_num)
    (mul_nonneg (by positivity) (integral_nonneg fun θ => (hle Y θ).1)),fun i => ?_⟩ hj'
  let S := (univ : Finset (Site a)).powerset.filter (fun X => i ∈ X)
  let B := (P.L:ℝ)^5
  have hsum := integral_mono
    (integrable_finsetSum S fun Y _ => (hi Y).const_mul (B^Y.card)) (integrable_const b)
    (show (fun θ => ∑ Y ∈ S, B^Y.card * w Y θ) ≤ fun _ => b from
      fun θ => (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (hle Y θ).2
        (by unfold B; positivity)).trans ((hr θ).bound i))
  rw [integral_finsetSum S (fun Y _ => (hi Y).const_mul (B^Y.card)),integral_const,
    smul_eq_mul,angular,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (by positivity)] at hsum
  simp only [integral_const_mul] at hsum
  have ht (Y) : B^Y.card * t Y = 2*((2*π)⁻¹ * (B^Y.card * ∫ θ, w Y θ ∂angular)) := by
    unfold t; ring
  change (∑ Y ∈ S, B^Y.card * t Y) ≤ 2*b
  simp only [ht,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (by positivity : 0 < 2*π)).mpr hsum)
    (by norm_num)

end DiscJet
end
end ConformalPhi4.Volume
