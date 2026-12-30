import ConformalPhi4.UV.Prefix.Change
import ConformalPhi4.UV.Prefix.Integration
import ConformalPhi4.Volume.FrontRatio

/-! 在同一裸环面上积分至观测层。两个背景的真空因子相消。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Tiling BMS Volume Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {a : ℕ} [NeZero a] {D : DCutoff} {ρ : Mollifier R3}
  {N : NoiseBasis ρ} {P : Plan N} {ε g m : ℝ} {A : D.Dynamics P ε} {n q : ℕ}
  {γ : Measure Sm} [NeZero P.L]

omit [NeZero a] in
lemma partition_eval (h : Front A g m n (bulkF A g m 0) (bulkF A g m n))
    (hg : 0 < g) (hq : 29 ≤ q+3) (law : D.Gaussian (scalingDimension ε) P.L n q γ)
    {ψ : Sm} (hp : ψ ∈ periodicSet ↑(q+3:ℕ)) :
    (partition D (scalingDimension ε) g m (DCutoff.side P.L n q) γ (shrink A n ψ) : ℂ) =
      emptyVac A g m q 0 n * density₀ (q+3) A g m n ψ := by
  have hh := h.integral (a := q+3) hq hp (γ := γ) (by simpa using law)
  simp only [Nat.add_sub_cancel] at hh
  simp_rw [bulkF_zero,sideAt_real,add_comm (shrink A n ψ)] at hh
  have hf : Measurable (fun φ : Sm => φ + shrink A n ψ) := measurable_id.add_const _
  have := law.1
  have := Measure.isProbabilityMeasure_map (μ := γ) hf.aemeasurable
  have hi := D.integrable_density (γ := γ.map (fun φ => φ + shrink A n ψ))
    hg (scalingDimension ε) m (DCutoff.side P.L n q)
  specialize hh (hi.comp_measurable hf).ofReal
  rw [integral_complex_ofReal] at hh
  exact hh

def errorPrice (D : DCutoff) (P : Plan N) (t : ℝ) :=
  Real.exp |changePrice D P t| * rootPrice P (probeSize D t) (probeReg D t P.κ) +
    rootPrice P 1 1

local instance (priority := high) errorDec (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

lemma relative_error (room : TerminalRoom A) (hc : Through A g m n) (ha : 29 ≤ a)
    (t : ℝ) (hr : ∀ X : Finset (Site a), reg P.κ X (probeAt D t a) ≤ probeReg D t P.κ) :
    ‖density₀ a A g m n (probeAt D t a) / density₀ a A g m n 0 /
      (Real.exp (changeAt A g m n t) : ℂ) - 1‖ ≤ errorPrice D P t * ε^2 := by
  have hr' : 0 ≤ probeReg D t P.κ := (Real.exp_pos _).le
  have hB : 1 ≤ probeSize D t := le_max_left ..
  have ha' : 3 ≤ a := by omega
  have hx := root_shift room.toRoom hc ha hB hr' (probe_dir ha' D t) hr 0
  have hz := root_shift room.toRoom hc ha le_rfl zero_le_one
    (Direction.zero zero_le_one _) (fun X => (reg_zero X P.κ).le) 0
  have hi : ‖(Real.exp (changeAt A g m n t) : ℂ)⁻¹‖ ≤ Real.exp |changePrice D P t| := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_neg]
    refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ((change_bound hc t).trans ?_))
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) A.small.pos.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by linarith [A.S.small.range.2]))
  refine (gas_error (K' := fun X => torusK A g m n a X (probeAt D t a))
    (terminal_ne_through room hc ha) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (central_weight ha' A g m t n) (fun _ => off_weight A g m t n)
    (fun _ => off_kernel A g m t n) (fun X => ?_)).trans ?_
  · obtain ⟨h₁,h₂,_⟩ := terminal_bounds_through room hc ha X
    rw [← terminal_eq_through hc X,Complex.norm_real,Real.norm_of_nonneg h₁.le]
    exact h₂
  rw [errorPrice,add_mul,mul_assoc]
  exact add_le_add ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hi (mul_nonneg (rootPrice_nn P hB hr') (sq_nonneg _)))) hz

omit [NeZero a] in
lemma response_error (room : TerminalRoom A)
    (h : Front A g m n (bulkF A g m 0) (bulkF A g m n))
    (hg : 0 < g) (hc : Through A g m n) (hq : 29 ≤ q+3)
    (law : D.Gaussian (scalingDimension ε) P.L n q γ) (t : ℝ)
    (hr : ∀ X : Finset (Site (q+3)), reg P.κ X (probeAt D t (q+3)) ≤ probeReg D t P.κ)
    {C : ℝ} (he : errorPrice D P t ≤ C) (hs : C * ε^2 ≤ 1/2) :
    |response D (scalingDimension ε) g m P.L n q γ t - changeAt A g m n t| ≤ 2*C * ε^2 := by
  have := law.1
  rw [mul_assoc]
  unfold response background
  dsimp only
  refine log_relative (partition_pos hg _ _ _ γ 0) (partition_pos hg _ _ _ γ _) hs ?_
  have hz := partition_eval h hg hq law (periodic_zero _)
  rw [map_zero] at hz
  rw [hz,← show shrink A n = scl (((P.L:ℝ)^n)^(-scalingDimension ε)) ((P.L:ℝ)^n)⁻¹ from rfl,partition_eval h hg hq law (probe_periodic _ D t),
    mul_div_mul_left _ _ (emptyVac_ne A g m q 0 n)]
  exact (relative_error room hc hq t hr).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

omit [NeZero a] [NeZero P.L] in
theorem finiteExpansion_of_boosted (D : DCutoff) (h27 : Boosted P 27) (h81 : Boosted P 81) :
    FiniteExpansion D P := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let C := max |errorPrice D P 1| |errorPrice D P 2|
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), P.A*e ≤ P.cL := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with e he
    rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  have hs : ∀ᶠ e in 𝓝[>] (0:ℝ), C * e^2 ≤ 1/2 := by
    have hv : Tendsto (fun e : ℝ => C*e^2) (𝓝[>] 0) (𝓝 0) := by
      simpa [C,Pi.mul_def] using ((continuous_const.mul (continuous_id.pow 2) :
        Continuous (fun e : ℝ => C * e^2)).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    exact (hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ h => le_of_lt h
  refine ⟨2*C,by unfold C; positivity,?_⟩
  filter_upwards [markRoom_eventually h27 h81 D,terminal_eventually h27 D,ht,hs]
    with ε hm hu he hs A g m hg n hc
  have hf := front_bulk_through (hm A) he hc
  filter_upwards [eventually_ge_atTop 29,(tendsto_add_atTop_nat 3).eventually (probe_reg D 1 P.κp.le),
    (tendsto_add_atTop_nat 3).eventually (probe_reg D 2 P.κp.le)] with q hq h₁ h₂ γ law t ht
  rcases ht with rfl | rfl
  · exact response_error (hu A) hf hg hc (by omega) law 1 h₁
      ((le_abs_self _).trans (le_max_left ..)) hs
  exact response_error (hu A) hf hg hc (by omega) law 2 h₂
    ((le_abs_self _).trans (le_max_right ..)) hs

end
end ConformalPhi4.Flow.FC.UV
