import ConformalPhi4.UV.Bulk.Bilocal

/-! 同场的 Q 与四次指数相乘。四十六次幂的代价由 B2 统一支付。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Bilocal

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {h d b : ℝ} {g m g' m' : ℂ} {c c' : ℝ}
local notation "V" => Space X

def loc (g m : ℂ) (c : ℝ) (x : X) (φ : V) :=
  potential Set.univ g m c (restrictField (singleton_subset_iff.mpr x.property) φ)

lemma sum_loc (g m : ℂ) (c : ℝ) :
    (fun φ : V => ∑ x : X, loc g m c x φ) = potential Set.univ g m c := by
  funext φ
  conv_rhs => unfold potential
  refine sum_congr rfl fun x _ => ?_
  rw [loc,one_integral,Set.univ_inter]
  refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
  unfold density blockValue
  rw [trace_restrictField (singleton_subset_iff.mpr x.property) φ ⟨x.val,mem_singleton_self _⟩ (zeroIndex 2) (cb_sub_cube hy)]

def negCost (h b : ℝ) := max 1 (0 + (↑(2:ℕ):ℝ)*(10*potCost h b))

lemma neg_pair (O : Orbit P ε) (hn : X.card ≤ 2) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hg : Near b d g g') (hm : Near b d m m') (hc : Near b d c c') (φ : V) :
    Deg O.S.rg.h d φ 4 (negCost O.S.rg.h b)
      (fun y => -potential Set.univ g m c y) (fun y => -potential Set.univ g' m' c' y) := by
  have ht : 1 ≤ O.S.rg.h := (by norm_num : (1:ℝ) ≤ 30).trans O.S.width
  have hp : 0 ≤ 10*potCost O.S.rg.h b := mul_nonneg (by norm_num) (potCost_nn _ hb)
  have hv (x : X) (_ : x ∈ univ) :
      Deg O.S.rg.h d φ 4 (10*potCost O.S.rg.h b) (loc g m c x) (loc g' m' c' x) := by
    let i := singleton_subset_iff.mpr x.property
    let ψ := restrictField i φ
    have hl : size ψ ≤ size φ := add_le_add le_rfl (direction_restrictField i φ)
    refine ⟨O.hpos,hd,hp,?_⟩
    exact (JetPair.restrict i φ (potential_pair (O.trace_one x.val) ht hb hd hg hm hc ψ).jet).mono hd
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos ψ).le hl 4) hp)
  have he := Deg.sum O.hpos hd hp univ (show (univ : Finset X).card ≤ 2 by simpa using hn) hv
  rw [sum_loc,sum_loc] at he
  have hs := (Deg.scalar O.hpos hd φ 0).sub he
  simp only [norm_zero,zero_sub] at hs
  exact hs.mono (le_max_right ..)

lemma stable (O : Orbit P ε) (I : O.S.rg.Shell) (hx : IsPoly P.L n X) (hn : X.card ≤ 2)
    (hc : InCouplingRange P.A O.S.gbar (1/6) g m) (φ : V) :
    ‖Complex.exp (-potential Set.univ g m (I.D.cov.C 0) φ)‖ ≤ 4 * allowance O φ := by
  have hv := ((estimate O I).stability X n hx.2 (blockRegion X)
    (region_meas _) (Set.Subset.refl _) g m hc).1
  rw [potential_full] at hv
  have ha := (value_le _ O.S.rg.h φ).trans (stableJet hv φ)
  have hb := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ha
  have h₁ : (2:ℝ)^X.card ≤ 4 := (pow_le_pow_right₀ one_le_two hn).trans_eq (by norm_num)
  refine hb.trans (mul_le_mul h₁ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num))
  have ht : 0 ≤ O.S.gbar * quarticOn (blockRegion X) φ :=
    mul_nonneg O.S.pos.le (sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
  have he : 0 ≤ P.κ * gradientEnergy φ :=
    mul_nonneg P.κp.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp)
  linarith only [ht,he]

def weightCost (O : Orbit P ε) (b : ℝ) :=
  2 * (cost O.S.rg.h b * (jetSum O.S.rg.h * ExpJet.factor 9 *
    (ExpJet.convertCost O.S.rg.h * negCost O.S.rg.h b)^10 * 4)) * massCost O ^ 46

lemma weightCost_nn (O : Orbit P ε) (hb : 0 ≤ b) : 0 ≤ weightCost O b := by
  have hh := jetSum_pos O.hpos
  have hp := zero_le_one.trans (ExpJet.factor_one 9)
  have hc := cost_nn O.hpos.le hb
  unfold weightCost; positivity

def weighted (L i : ℕ) (g m : ℂ) (C : E3 → ℝ) (w : WeightedKernels) (φ : V) :=
  localQ L i g C w φ * cellFactor g m (C 0) φ

lemma combine (O : Orbit P ε) (hx : IsPoly P.L n X) (hn : X.card ≤ 2)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (φ : V)
    {Q R F G : Space X → ℂ}
    (hq : Deg O.S.rg.h d φ 6 (cost O.S.rg.h b) Q R)
    (hf : Deg O.S.rg.h d φ 4 (negCost O.S.rg.h b) F G)
    (ha : ‖Complex.exp (F φ)‖ ≤ 4 * allowance O φ)
    (hg : ‖Complex.exp (G φ)‖ ≤ 4 * allowance O φ) :
    JetPair O.S.rg.h d (weightCost O b * largeReg P.κ φ) φ
      (fun y => Q y * Complex.exp (F y)) (fun y => R y * Complex.exp (G y)) := by
  have ha' : 1 ≤ negCost O.S.rg.h b := le_max_left ..
  have he := ExpJet.exp_pair O.hpos
    (one_le_mul_of_one_le_of_one_le ha' (one_le_pow₀ (size_one φ))) hd hf.jet
    (mul_nonneg (by norm_num) (allowance_pos ..).le) ha hg
  refine (hq.jet.mul he O.hpos.le hd).mono hd ?_
  let c := 2 * (cost O.S.rg.h b * (jetSum O.S.rg.h * ExpJet.factor 9 *
    (ExpJet.convertCost O.S.rg.h * negCost O.S.rg.h b)^10 * 4))
  have h₁ := jetSum_pos O.hpos
  have h₂ := zero_le_one.trans (ExpJet.factor_one 9)
  have h₃ := cost_nn O.hpos.le hb
  have hc : 0 ≤ c := by unfold c; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (absorb_le (by decide : 46 ≤ 50) O hx (hn.trans (by decide)) φ) hc).trans_eq (mul_assoc ..).symm)
  unfold ExpJet.price c
  rw [← mul_assoc (ExpJet.convertCost _) (negCost ..),mul_pow,← pow_mul]
  exact le_of_eq (by ring)

structure Data (O : Orbit P ε) (I J : O.S.rg.Shell) (g m g' m' : ℂ)
    (w v : WeightedKernels) (b d : ℝ) : Prop where
  gc : Near b d g g'
  mc : Near b d m m'
  cov : CovPair b d I.D.cov.C J.D.cov.C
  kernels : KernelPair b d w v
  left : FiniteKernel w
  right : FiniteKernel v
  cg : InCouplingRange P.A O.S.gbar (1/6) g m
  cg' : InCouplingRange P.A O.S.gbar (1/6) g' m'

theorem estimate_pair {I : O.S.rg.Shell} {w v : WeightedKernels}
    (H : Data O I J g m g' m' w v b d) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hx : IsPoly P.L n X) (hn : X.card ≤ 2) :
    fieldNorm O.S.rg.h P.κ
      (weighted (X := X) P.L n g m I.D.cov.C w - weighted P.L n g' m' J.D.cov.C v) ≤
    ENNReal.ofReal (weightCost O b * d) := by
  apply JetPair.norm (weightCost_nn O hb) hd
  intro φ
  have hh : 1 ≤ O.S.rg.h := (by norm_num : (1:ℝ) ≤ 30).trans O.S.width
  have hq := q_pair (trace O hx.2) P.odd.pos hx hn hh hd hb H.gc H.cov
    (sm_cont I.D.C).measurable (sm_cont J.D.C).measurable H.kernels H.left H.right φ
  have hf := neg_pair O hn hb hd H.gc H.mc (H.cov 0).1 φ
  exact combine O hx hn hd hb φ hq hf (stable O I hx hn H.cg φ) (stable O J hx hn H.cg' φ)

end Bilocal

end
end ConformalPhi4.Flow.FC.UV.Bulk
