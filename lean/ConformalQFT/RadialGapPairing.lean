import ConformalQFT.RadialGapPolynomial

/-! The loss in a single interpolation may be chosen arbitrarily small.
Induction adds one arbitrary exterior test, without a polarization formula. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics
open Interpolation
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n r : ℕ} {u : Fin r → ConformalQFT.Test}
    {v : Fin n → ConformalQFT.Test} {δ K β : ℝ}
local notation "Δ" => scalingDimension ε
local notation "τ" => Real.log P.L

theorem pairing_decay (d : Limit.PointCase F U ν) (V : Point.Paths F K)
    (hδ : 0 < δ) (hr : 0 < r) (hu : Window δ u) (c : Channel) (hc : c.allowed r)
    (hv : Compact v) (hβ : β ∈ Set.Ioo 0 (c.exponent Δ)) (R M : ℝ) (hM : 0 ≤ M) :
    ∃ H ≥ (0:ℝ), ∀ k : ℕ, ∀ f, Limit.BoundedTest R M f →
      |pairing ν (process ν Δ τ c u k) v f| ≤ H * Real.exp (-(k*τ)*β) := by
  have := d.data.moments.prob
  have he := d.data.moments.exp
  have hb := d.data.moments.lapBound
  have hτ := Real.log_pos P.L1
  induction n generalizing β R M with
  | zero =>
    obtain ⟨H,hH,hh⟩ := exponential_decay d V hδ hr hu c hc R M hM
    refine ⟨H,hH,fun k f hf => ?_⟩
    simp only [Interpolation.pairing,Interpolation.integrand,poly,univ_eq_empty,prod_empty,mul_one,process]
    rw [signed_exp he (refl_invariant d) (u := scaledTests Δ ((k+1:ℕ)*τ) u)
      (hu.1.scale _ _) hf.compact]
    exact (hh k f hf).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hβ.2.le (neg_nonpos.mpr (by positivity)))) hH)
  | succ n ih =>
    obtain ⟨γ,hγ,hγ'⟩ := exists_between hβ.2
    obtain ⟨p,a,hp,ha,hγa,hpa⟩ := choose_order hγ
    obtain ⟨R',M',hm,hl⟩ := line_bound (hv 0) R M hM
    let w := fun i : Fin n => v i.succ
    have hw : Compact w := fun i => hv _
    obtain ⟨H,hH,hh⟩ := ih hw ⟨hβ.1.trans hγ,hγ'⟩ R' M' hm
    obtain ⟨J,hJ,hj⟩ := integrand_bound he hb hw R' M' hm
    let L := (∫ φ, signed c ν u φ ^ 2 ∂ν) + J
    have hL : 0 ≤ L := add_nonneg (integral_nonneg fun _ => sq_nonneg _) hJ
    have ht : 0 ≤ Interpolation.total p := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨Interpolation.total p * H + Interpolation.total p * p.factorial * (L+L),
      by positivity, fun k f hf => ?_⟩
    let t := (k:ℝ)*τ
    have ht' : 0 ≤ t := by unfold t; positivity
    let h := Real.exp (-t*a)
    have h₀ : 0 < h := Real.exp_pos _
    have h₁ : h ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht') ha.le)
    let Y := process ν Δ τ c u k
    have hY : Continuous Y := signed_continuous ..
    have hi : Integrable (fun φ => Y φ^2) ν := signed_square he (hu.1.scale _ _) _
    let S := ∑ i ∈ range p, coeff p i * pairing ν Y w (f + (node p i*h) • v 0)
    have hS : |S| ≤ Interpolation.total p * H * Real.exp (-t*γ) := by
      rw [Interpolation.total,sum_mul,sum_mul]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
      rw [abs_mul,mul_assoc]
      have hm : |node p i*h| ≤ 2 := by
        rw [abs_mul,abs_of_pos h₀]
        exact (mul_le_one₀ (node_le hi) h₀.le h₁).trans one_le_two
      exact mul_le_mul_of_nonneg_left (hh k _ (hl f hf _ hm)) (abs_nonneg _)
    have h₂ (s : ℝ) (hs : |s| ≤ 2) :
        (∫ φ, |integrand Y w (f+s • v 0) φ| ∂ν) ≤ L :=
      (hj Y hY hi _ (hl f hf s hs)).2.trans_eq
        (congrArg (· + J) (process_square d u c k))
    refine optimize (by positivity) (by positivity) ht' hγa hpa ?_
    change h * |pairing ν Y v f| ≤ _
    rw [← abs_of_pos h₀,← abs_mul]
    have ht₂ (x : ℝ) : |x| ≤ |S| + |S-x| := by
      simpa only [sub_sub_cancel] using abs_sub S (S-x)
    refine (ht₂ _).trans (add_le_add hS ?_)
    have herr := integral_error he hb hv hp h₀.le h₁ hY hi hf.compact
    exact herr.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (h₂ 2 (by norm_num)) (h₂ (-2) (by norm_num))) (by positivity)).trans_eq (by ring))

theorem polynomial_decay (d : Limit.PointCase F U ν) (V : Point.Paths F K)
    (hδ : 0 < δ) (hr : 0 < r) (hu : Window δ u) (c : Channel) (hc : c.allowed r)
    (hv : Compact v) (hβ : β ∈ Set.Ioo 0 (c.exponent Δ)) :
    ∃ H ≥ (0:ℝ), ∀ k : ℕ,
      |∫ φ, process ν Δ τ c u k φ * poly v φ ∂ν| ≤ H * Real.exp (-(k*τ)*β) := by
  obtain ⟨H,hH,hh⟩ := pairing_decay d V hδ hr hu c hc hv hβ 0 0 le_rfl
  refine ⟨H,hH,fun k => ?_⟩
  simpa only [Interpolation.pairing,Interpolation.integrand,map_zero,Real.exp_zero,mul_one] using
    hh k 0 (bounded_zero 0 le_rfl)

end
end ConformalQFT.Radial.Mark
