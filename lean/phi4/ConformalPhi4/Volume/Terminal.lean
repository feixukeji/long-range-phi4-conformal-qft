import ConformalPhi4.Volume.Reality
import ConformalPhi4.Volume.EndGas

/-! Zero-field gas estimates for the autonomous model and the quotient.
The volume of the torus does not enter any smallness condition. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS GasLog Cluster Polymer Extraction Ins Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]

def zeroV (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :=
  wc (quartic A g m n) (massTerm A g m n) (A.J.D.cov.C 0) 0

def endK (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset (Site a)) :=
  (torusK A g m n a X 0).re

def plainK (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (X : Finset Blk) :=
  (A.bulkInput g m n X 0).re

def endCost (P : Plan N) (ε : ℝ) := bulkConstant P * ε^2

structure TerminalRoom (A : D.Dynamics P ε) : Prop extends Room A where
  quarter : endCost P ε ≤ 1/4
  log : P.coeff * ε + 6 * endCost P ε ≤ Real.log 2 / 2

lemma bulkConstant_pos (P : Plan N) : 0 < bulkConstant P := by
  have := P.Cp; have := P.Ap; unfold bulkConstant coeff; positivity

lemma endCost_nonneg (P : Plan N) (ε : ℝ) : 0 ≤ endCost P ε :=
  mul_nonneg (bulkConstant_pos P).le (sq_nonneg _)

omit [NeZero P.L] in
theorem terminal_eventually (hp : Boosted P 27) (D : DCutoff) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P e, TerminalRoom A := by
  have h : Continuous (endCost P) := by unfold endCost; fun_prop
  have h' : Continuous fun e => P.coeff*e + 6*endCost P e := by fun_prop
  have h₁ : endCost P 0 < 1/4 := by norm_num [endCost]
  have h₂ : P.coeff*0 + 6*endCost P 0 < Real.log 2 / 2 := by
    simpa [endCost] using half_pos (Real.log_pos (one_lt_two : (1:ℝ) < 2))
  filter_upwards [room_eventually hp D,
    mem_nhdsWithin_of_mem_nhds (h.continuousAt.preimage_mem_nhds (ge_mem_nhds h₁)),
    mem_nhdsWithin_of_mem_nhds (h'.continuousAt.preimage_mem_nhds (ge_mem_nhds h₂))] with e he hu hv A
  exact ⟨he A,hu,hv⟩

omit [NeZero P.L] in
theorem terminal_good (hc : A.Critical g m) (n : ℕ) :
    Flow.Good (D.center P.L ε/2) (P.coeff*ε) (quartic A g m n) (massTerm A g m n)
      (A.J.D.cov.C 0) := by
  have h₁ : |A.J.D.cov.C 0| ≤ N.K₁ := by
    have hh := (A.J.D.shortDistance 0 (zeroIndex 2).property 0 (by simp [euclideanLength])).1
    rw [pa_zero] at hh; exact hh
  have h₂ : |quartic A g m n - D.center P.L ε| ≤ D.center P.L ε/2 := by
    have hh : 2*A.S.rg.a ≤ D.center P.L ε/2 := A.S.scales.box.quartic
    change |D.center P.L ε + (A.path g m n).1 - _| ≤ _
    rw [add_sub_cancel_left]
    exact (hc.2.1 n).trans (by linarith [A.S.rg.ap])
  have h₃ : |massTerm A g m n| ≤ ε := by
    refine (hc.2.2.1 n).trans ?_
    rw [Real.rpow_two,sq,← mul_assoc]
    exact mul_le_of_le_one_left A.S.small.range.1.le A.S.small.m
  obtain ⟨_,hl,hu,hc₂,hc₀,_⟩ := wick_coefficient_bounds A.S.small.range.1 N.lo_pos
    A.S.estimates.1 A.S.estimates.2.1 h₂ h₃ h₁
  exact ⟨hl,hu,hc₂,hc₀⟩

omit [NeZero P.L] in
lemma zeroV_le (hc : A.Critical g m) (n : ℕ) : |zeroV A g m n| ≤ P.coeff*ε := by
  simpa [zeroV,wc] using (terminal_good hc n).c0

omit [NeZero P.L] in
theorem endGas_of_sum {ι : Type} {T : ι → ι → Prop} {Λ : Finset ι} {k : Finset ι → ℝ}
    (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x)
    (hd : ∀ x ∈ Λ, (Λ.filter (T x)).card ≤ 27)
    (hk : ∀ X, ¬ Conn T X → k X = 0)
    (hb : ∀ x ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), ((P.L:ℝ)^5)^Y.card * |k Y| ≤
      endCost P ε) (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ) :
    EndGas T Λ (fun _ => zeroV A g m n) k (P.coeff*ε) (endCost P ε) := by
  refine ⟨⟨hr,hs,hd,fun _ => Jet.d2at_const _ _,fun Y _ => ?_,fun x hx => ?_,
    room.quarter,by norm_num⟩,fun _ _ => zeroV_le hc n,hk,endCost_nonneg _ _,room.log⟩
  · rw [Jet.J_const,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (hb x hx)
  refine sum_le_sum fun Y _ => ?_
  have hv : zeroV A g m n ≤ Real.log 2 := (le_abs_self _).trans
    ((zeroV_le hc n).trans (by linarith [room.log,endCost_nonneg P ε,Real.log_pos one_lt_two]))
  have hprod : |∏ _i ∈ Y, Real.exp (zeroV A g m n)| ≤ 2^Y.card := by
    rw [abs_of_pos (prod_pos (fun _ _ => Real.exp_pos _)),prod_const]
    exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.exp_le_exp.mpr hv).trans_eq
      (Real.exp_log zero_lt_two)) _
  rw [activity,abs_mul,mul_left_comm,mul_comm _ |k Y|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (4096 * 2^27:ℝ)^Y.card)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((show (4096:ℝ) * 2^27 * 2 ≤ 65536^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) P.large _)) _

lemma endK_le (room : Room A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a)
    (Y : Finset (Site a)) : |endK a A g m n Y| ≤ starCost a A g m n Y := by
  have hf := (torusK_uniform room hc n ha).1 Y
  have ht := ne_top_of_le_ne_top hf.2 (zeroCost_le room.radii Y _ _)
  refine (Complex.abs_re_le_norm _).trans ((ENNReal.ofReal_le_iff_le_toReal ht).mp ?_)
  refine le_iSup_of_le 0 (le_iSup_of_le (Direction.zero (t_pos A).le Y) ?_)
  apply ENNReal.ofReal_le_ofReal
  simpa only [along,zero_smul,add_zero] using JetN.norm_le_Jn 9 (along (torusK A g m n a Y) 0 0) 0

theorem endGas_periodic (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) :
    EndGas Adj univ (fun _ => zeroV A g m n) (endK a A g m n) (P.coeff*ε) (endCost P ε) := by
  have hu := (torusK_bounds room.toRoom hc n ha).2
  refine endGas_of_sum adj_refl (fun _ _ => adj_symm) (fun x _ => degree _ x) ?_ ?_ room hc n
  · intro X hx; simp [endK,torusK_supported A g m n X hx]
  intro x _
  have hh := hu.bound x
  unfold rootSum at hh
  refine le_trans (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left
    (endK_le room.toRoom hc n ha Y) (by positivity)) ?_
  convert! hh using 1

end
end ConformalPhi4.Volume
