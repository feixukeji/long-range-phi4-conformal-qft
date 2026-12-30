import ConformalQFT.BridgeEndRoots

/-! At zero field, the real periodic activities define a terminal gas.
The vacuum denominator and all the hole ratios use the same gas. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Room TerminalRoom Adj EndGas endCost endCost_nonneg ratio Z
  outsideGas outside_empty endRatio periodic_zero)
open GasLog Cluster Polymer Extraction Ins
open scoped ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local instance high] endEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (y : A.S.rg.Point) {a : ℕ} [NeZero a]
    (ha : 29 ≤ a) (h : A.S.rg.size y ≤ 1) {K : Activities a}

namespace End

def vacuum := wc (A.S.rg.gbar + y.1) y.2.1 (A.J.D.cov.C 0) 0

include h in
lemma good :
    Flow.Good (D.center P.L ε / 2) (P.coeff * ε) (A.S.rg.gbar + y.1) y.2.1
      (A.J.D.cov.C 0) := by
  have h₁ : |A.J.D.cov.C 0| ≤ N.K₁ := by
    have hc := (A.J.D.shortDistance 0 (zeroIndex 2).property 0 (by simp [euclideanLength])).1
    rw [pa_zero] at hc
    exact hc
  have h₂ : |A.S.rg.gbar + y.1 - D.center P.L ε| ≤ D.center P.L ε/2 := by
    have hh : 2*A.S.rg.a ≤ D.center P.L ε/2 := A.S.scales.box.quartic
    change |D.center P.L ε + y.1 - _| ≤ _
    rw [add_sub_cancel_left]
    exact ((A.S.rg.coord y).1.trans (mul_le_of_le_one_left A.S.rg.ap.le h)).trans
      (by linarith [A.S.rg.ap])
  obtain ⟨_,hl,hu,hc₂,hc₀,_⟩ := wick_coefficient_bounds A.S.small.range.1 N.lo_pos
    A.S.estimates.1 A.S.estimates.2.1 h₂ (mass A y h) h₁
  exact ⟨hl,hu,hc₂,hc₀⟩

lemma weight_zero (i : Volume.Site a) :
    onSite A y (A.J.D.cov.C 0) 0 i = (Real.exp (-vacuum A y) : ℂ) := by
  let x := Volume.block 0 (Volume.rep i)
  have he := Volume.bare_potential A.S.rg.hσ (NeZero.pos a) (periodic_zero a)
    (A.S.rg.gbar + y.1) y.2.1 (A.J.D.cov.C 0) x
  rw [Volume.potential_wc,show Volume.reduce a x.pos = i from Volume.reduce_rep i] at he
  have hv : (∫ z in cb x, wc (A.S.rg.gbar + y.1) y.2.1 (A.J.D.cov.C 0)
      (((0:Sm):E3 → ℝ) z)) = vacuum A y := by
    change (∫ _z in cb x, vacuum A y) = _
    simp [Measure.real]
  rw [hv,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  exact he

lemma value_le (room : Room A) (hk : Uniform A K) (Y : Finset (Volume.Site a)) :
    |(K Y 0).re| ≤ (Volume.zeroCost A.S.rg.t Y (K Y)).toReal := by
  refine (Complex.abs_re_le_norm _).trans
    ((ENNReal.ofReal_le_iff_le_toReal (zero_finite A room hk Y)).mp ?_)
  refine le_iSup_of_le 0 (le_iSup_of_le (Volume.Direction.zero (Volume.t_pos A).le Y) ?_)
  apply ENNReal.ofReal_le_ofReal
  simpa only [Volume.along,zero_smul,add_zero] using JetN.norm_le_Jn 9 (Volume.along (K Y) 0 0) 0

include ha h in
lemma end_gas (room : TerminalRoom A) (hk : Uniform A K) (he : Aligned A y A.J.D.cov.C K) :
    EndGas Adj univ (fun _ : Volume.Site a => vacuum A y) (fun X => (K X 0).re)
      (P.coeff*ε) (endCost P ε) := by
  have hb := (roots A A.J y ha h room.toRoom hk he).2
  have hz : |vacuum A y| ≤ P.coeff*ε := by simpa [vacuum,wc] using (good A y h).c0
  refine ⟨⟨Volume.adj_refl,fun _ _ => Volume.adj_symm,fun x _ => Volume.degree _ x,
    fun _ => Jet.d2at_const _ _,fun Y _ => ?_,fun x _ => ?_,room.quarter,by norm_num⟩,
    fun _ _ => hz,?_,endCost_nonneg _ _,room.log⟩
  · rw [Jet.J_const,Complex.norm_real,Real.norm_eq_abs]
  · refine le_trans ?_ (hb.bound x)
    unfold Volume.rootSum
    refine sum_le_sum fun Y _ => ?_
    have hv : vacuum A y ≤ Real.log 2 := (le_abs_self _).trans
      (hz.trans (by linarith [room.log,endCost_nonneg P ε,Real.log_pos one_lt_two]))
    have hprod : |∏ _i ∈ Y, Real.exp (vacuum A y)| ≤ 2^Y.card := by
      rw [abs_of_pos (prod_pos (fun _ _ => Real.exp_pos _)),prod_const]
      exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.exp_le_exp.mpr hv).trans_eq
        (Real.exp_log zero_lt_two)) _
    rw [Volume.activity,abs_mul,mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (value_le A room.toRoom hk Y) (by positivity))
    rw [mul_comm _ |(K Y 0).re|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (4096 * 2^27:ℝ)^Y.card)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((show (4096:ℝ) * 2^27 * 2 ≤ 65536^5 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) P.large _)) _
  intro X hx
  simp [hk.2.1 X hx]

end End

include ha h in
theorem terminal (room : TerminalRoom A) (hk : Uniform A K) (he : Aligned A y A.J.D.cov.C K) :
    gas A y (A.J.D.cov.C 0) K 0 ≠ 0 ∧
    ∀ X, ‖ratio (onSite A y (A.J.D.cov.C 0) 0) (fun Y => K Y 0) X‖ ≤ 2^X.card := by
  have H := End.end_gas A y ha h room hk he
  let v := fun _ : Volume.Site a => End.vacuum A y
  let k := fun X => (K X 0).re
  have hK : (fun X => (k X : ℂ)) = fun X => K X 0 :=
    funext fun X => Complex.conj_eq_iff_re.mp (hk.2.2.1 X 0 (periodic_zero a))
  have hv := funext (End.weight_zero A y (a := a))
  constructor
  · have hh := (H.formula (empty_subset _)).1
    rw [outside_empty] at hh
    rw [gas,Z,hv,← hK]
    simpa only [gasOn,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,k]
      using Complex.ofReal_ne_zero.mpr hh.ne'
  intro X
  have heq : (endRatio Adj univ v k X : ℂ) =
      ratio (onSite A y (A.J.D.cov.C 0) 0) (fun Y => K Y 0) X := by
    rw [endRatio,outside_empty,Volume.ratio,Z,hv,← hK]
    simp only [outsideGas,gOut,gasOn,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_prod,v]
  obtain ⟨hp,hu,_⟩ := H.single (subset_univ X) (mul_nonneg P.coeff_pos.le A.small.pos.le)
  rw [← heq,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact hu

end
end ConformalQFT.Lattice.Bridge
