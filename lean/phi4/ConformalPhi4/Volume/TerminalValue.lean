import ConformalPhi4.Volume.Terminal

/-! Identification of the finite-volume denominator, and (3.4) for
the actual terminal activities on both lattices. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS GasLog Cluster Polymer Extraction Ins Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]

omit [NeZero P.L] in
theorem plain_supported (hc : A.Critical g m) (n : ℕ) (Y) (hy : ¬ Conn (Tch P.L) Y) :
    plainK A g m n Y = 0 := by
  have hh := stepInputK_supported (A.J.D.C:E3 → ℝ) (u := A.input g m n) (hc.adm n).support
  change (stepInputK _ _ _ _ _ _).re = _
  erw [hh Y (fun h => hy h.1)]
  rfl

omit [NeZero P.L] in
theorem endGas_plain (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
    {Λ : Finset Blk} (hΛ : ∀ x ∈ Λ, x.lev = 0) :
    EndGas (Tch P.L) Λ (fun _ => zeroV A g m n) (plainK A g m n) (P.coeff*ε) (endCost P ε) := by
  refine endGas_of_sum (tch_refl P.odd.pos) (fun _ _ => tch_symm) (uniform_degree P.odd.pos hΛ)
    (plain_supported hc n) ?_ room hc n
  intro x hx
  refine finite_pinned (endCost_nonneg P ε) ?_ hΛ (plain_supported hc n) hx
  have h := (hc.input_bounds room.small n).2
  refine (polymerNorm_mono_poly (v := fun Y => zeroFieldNorm A.S.rg.t (A.bulkInput g m n Y))
    (fun Y _ => (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans
      (value_le_zero _ _))).trans (h.trans ?_)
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

def terminal (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :=
  endRatio Adj univ (fun _ => zeroV A g m n) (endK a A g m n)

def plainRatio (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (Λ : Finset Blk) :=
  endRatio (Tch P.L) Λ (fun _ => zeroV A g m n) (plainK A g m n)

omit [NeZero P.L] in
lemma siteWeight_zero (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (i : Site a) :
    siteWeight a A g m n 0 i = (Real.exp (-zeroV A g m n) : ℂ) := by
  let x := block 0 (rep i)
  have he := bare_potential A.S.rg.hσ (NeZero.pos a) (periodic_zero a)
    (quartic A g m n) (massTerm A g m n) (A.J.D.cov.C 0) x
  rw [potential_wc,show reduce a x.pos = i from reduce_rep i] at he
  have hv : (∫ y in cb x, wc (quartic A g m n) (massTerm A g m n) (A.J.D.cov.C 0)
      (((0:Sm):E3 → ℝ) y)) = zeroV A g m n := by
    change (∫ _y in cb x, zeroV A g m n) = _
    simp [Measure.real]
  rw [hv,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  unfold siteWeight
  rw [← wick_eq A]; exact he

lemma endK_cast (hc : A.Critical g m) (n : ℕ) :
    (fun X => (endK a A g m n X : ℂ)) = fun X => torusK A g m n a X 0 :=
  funext fun X => Complex.conj_eq_iff_re.mp (torusK_real hc n X 0)

theorem terminal_eq (hc : A.Critical g m) (n : ℕ) (X : Finset (Site a)) :
    (terminal a A g m n X : ℂ) =
      ratio (siteWeight a A g m n 0) (fun Y => torusK A g m n a Y 0) X := by
  have hv := funext (siteWeight_zero (a := a) A g m n)
  rw [terminal,endRatio,outside_empty,ratio,Z,hv,← endK_cast hc n]
  simp only [outsideGas,gOut,gasOn,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_prod]

theorem terminal_ne (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) :
    Z (siteWeight a A g m n 0) (fun Y => torusK A g m n a Y 0) ≠ 0 := by
  have hh := ((endGas_periodic room hc n ha).formula (empty_subset _)).1
  rw [outside_empty] at hh
  rw [Z,funext (siteWeight_zero A g m n),← endK_cast hc n]
  simpa only [gasOn,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
    using Complex.ofReal_ne_zero.mpr hh.ne'

local instance (priority := high) terminalEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
theorem terminal_bounds (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
    (ha : 29 ≤ a) (X : Finset (Site a)) :
    let r := terminal a A g m n
    0 < r X ∧ r X ≤ 2^X.card ∧
      |r X - 1| ≤ 2^X.card * (2/Real.log 2) * (P.coeff*ε + 6*endCost P ε) ∧
      ∀ (Y : Finset (Site a)) (d : ℕ), Disjoint X Y → Gap Adj univ X Y d →
        |r (X ∪ Y) - r X*r Y| ≤ 2^(X.card+Y.card) * (2/Real.log 2) * (6*endCost P ε/2^d) := by
  have H := endGas_periodic room hc n ha
  obtain ⟨h₁,h₂,h₃⟩ := H.single (subset_univ X) (mul_nonneg P.coeff_pos.le A.S.small.range.1.le)
  exact ⟨h₁,h₂,h₃,fun Y d hd hg => H.connected (subset_univ X) (subset_univ Y) hd hg⟩

end
end ConformalPhi4.Volume
