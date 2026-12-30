import ConformalPhi4.UV.Prefix.Bounds

/-! 同一周期算子在有限前缀上的估计。不假设此后仍处于临界盒。 -/
namespace ConformalPhi4.Volume
noncomputable section
open Flow.FC.UV (Through)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/- Volume/Reality 的有限前缀形式。 -/
section
open MeasureTheory Finset
open scoped ComplexConjugate
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Classical
variable {a L : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε}

theorem real_coef_through {n : ℕ} (h : Through A g m n) (X : Finset Blk) (i : Fin 6) :
    conj (stepRCoef P.L ε A.J.D.cov A.J.M.P (A.input g m n) X i) =
      stepRCoef P.L ε A.J.D.cov A.J.M.P (A.input g m n) X i := by
  let u := A.input g m n
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ X
  have hu := A.S.rg.real_input (A.path g m n)
  have hr (φ) : conj (u.R X φ) = u.R X φ := by
    by_cases hp : IsPoly P.L 0 X
    · exact Complex.conj_eq_iff_im.mpr (hu.2.2.2 X hp φ)
    rw [show u.R X φ = 0 from (h.adm).support X hp φ,map_zero]
  have hj (v : BMS.Field A.S.rg.σ A.S.rg.hσ X) (k : ℕ) :
      conj (iteratedDeriv k (fun t : ℝ => averagedR A.J.M.P R (u.R X) (t • v)) 0) =
      iteratedDeriv k (fun t : ℝ => averagedR A.J.M.P R (u.R X) (t • v)) 0 :=
    real_iter (fun t => real_integral fun ζ => hr _) _ _
  have hg : conj u.g = u.g := Complex.conj_eq_iff_im.mpr hu.1
  have hm : conj u.m = u.m := Complex.conj_eq_iff_im.mpr hu.2.1
  change conj (stepRCoef P.L ε A.J.D.cov A.J.M.P u X i) = _
  unfold stepRCoef extractR
  apply real_remainder _ _ _ _ _ _ _ _ hg hm (hj _ _) (hj _ _) (hj _ _)
  intro j
  dsimp only
  rw [map_div₀,map_sub,map_sub,hj,hj,hj,map_ofNat]

theorem real_zero_through {n : ℕ} (h : Through A g m n) (W : Finset Blk) (l : Blk) :
    conj (localZero A g m n W l) = localZero A g m n W l := by
  have hg : conj (A.input g m n).g = (A.input g m n).g := by rw [← quartic_eq]; simp
  simp [localZero,stepF₀,extractF₀,wickConstant,hg,real_coef_through h,map_ofNat]

theorem real_field_through {n : ℕ} (h : Through A g m n) (φ : Sm) (W : Finset Blk) (l : Blk) :
    conj (localField A g m n φ W l) = localField A g m n φ W l := by
  have hg : conj (A.input g m n).g = (A.input g m n).g := by rw [← quartic_eq]; simp
  have hh := real_zero_through h W l
  unfold localZero stepF₀ at hh
  unfold localField stepF₁ extractF₁
  rw [map_sub,map_add,hh]
  refine congrArg (· - _) (congrArg₂ (· + ·) ?_ ?_)
  · unfold extractQ
    rw [map_mul]
    simp only [map_pow,map_mul,hg,Complex.conj_ofReal]
    exact congrArg (_ * ·) (real_integral fun x => by simp [map_ofNat])
  unfold localExtractR
  rw [map_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ => real_integral fun y => ?_
  simp [extractionPolynomial,real_coef_through h]
variable [NeZero a] [NeZero P.L]

theorem torusK_real_through {n : ℕ} (h : Through A g m n) (X : Finset (Site a)) (φ : Sm) :
    conj (torusK A g m n a X φ) = torusK A g m n a X φ := by
  induction n generalizing a X φ with
  | zero => simp [torusK]
  | succ n ih =>
    have prev := h.prev
    let s := actual a A g m n φ
    let k := inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))
    have hv (x) : conj (s.v x) = s.v x := Complex.conj_ofReal _
    have hp (x ζ) : conj (s.p x ζ) = s.p x ζ := by
      simp only [s,actual,Slice.initial,map_sub,bare,Complex.conj_ofReal]
    have hk (Y ζ) : conj (k Y ζ) = k Y ζ := ih prev Y _
    have hf (W i) : conj (s.factor W i) = s.factor W i := by
      simp only [Slice.factor,← Complex.exp_conj,map_add]
      simp only [s,actual,Slice.initial,pinnedExtract,real_zero_through prev,real_field_through prev]
    have he (i) : conj (s.vac i) = s.vac i := by
      simp only [Slice.vac,map_prod,← Complex.exp_conj]
      simp only [s,actual,Slice.initial,pinnedExtract,real_zero_through prev]
    have hu (i) : conj (s.grouped i) = s.grouped i := by
      simp only [Slice.grouped,Extraction.wt,map_prod,hv]
    have hs (Y) : conj (s.integrated (lawAt A a) k Y) = s.integrated (lawAt A a) k Y := by
      unfold Slice.integrated 𝒮 Extraction.act
      rw [map_sum]
      refine sum_congr rfl fun C _ => ?_
      rw [wgt]
      split
      · rw [map_mul]
        refine congrArg₂ (· * ·) (real_integral fun ζ => ?_) ?_
        · simp only [Pi.mul_apply,Finset.prod_apply,map_mul,map_prod,hk,hp]
        simp only [Extraction.wt,map_prod,hv]
      exact map_zero _
    rw [torusK]
    change conj (s.output (lawAt A a) k X) = s.output (lawAt A a) k X
    simp only [Slice.output,extr,Extraction.act,term,newW,Kt,Jp,Extraction.wt,
      apply_ite (conj : ℂ → ℂ),map_mul,map_sum,map_prod,map_sub,map_inv₀,map_one,map_zero,
      he,hu,hf,hs]

end

/- Volume/Terminal 的有限前缀形式。 -/
section
open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS GasLog Cluster Polymer Extraction Ins Classical
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
omit [NeZero P.L] in

theorem terminal_good_through {n : ℕ} (hc : Through A g m n) :
    Flow.Good (D.center P.L ε/2) (P.coeff*ε) (quartic A g m n) (massTerm A g m n)
      (A.J.D.cov.C 0) := by
  have h₁ : |A.J.D.cov.C 0| ≤ N.K₁ := by
    have hh := (A.J.D.shortDistance 0 (zeroIndex 2).property 0 (by simp [euclideanLength])).1
    rw [pa_zero] at hh; exact hh
  have h₂ : |quartic A g m n - D.center P.L ε| ≤ D.center P.L ε/2 := by
    have hh : 2*A.S.rg.a ≤ D.center P.L ε/2 := A.S.scales.box.quartic
    change |D.center P.L ε + (A.path g m n).1 - _| ≤ _
    rw [add_sub_cancel_left]
    exact (hc.quartic).trans (by linarith [A.S.rg.ap])
  have h₃ : |massTerm A g m n| ≤ ε := by
    exact hc.mass
  obtain ⟨_,hl,hu,hc₂,hc₀,_⟩ := wick_coefficient_bounds A.S.small.range.1 N.lo_pos
    A.S.estimates.1 A.S.estimates.2.1 h₂ h₃ h₁
  exact ⟨hl,hu,hc₂,hc₀⟩
omit [NeZero P.L] in

lemma zeroV_le_through {n : ℕ} (hc : Through A g m n) : |zeroV A g m n| ≤ P.coeff*ε := by
  simpa [zeroV,wc] using (terminal_good_through hc).c0
omit [NeZero P.L] in

theorem endGas_of_sum_through {ι : Type} {T : ι → ι → Prop} {Λ : Finset ι} {k : Finset ι → ℝ}
    (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x)
    (hd : ∀ x ∈ Λ, (Λ.filter (T x)).card ≤ 27)
    (hk : ∀ X, ¬ Conn T X → k X = 0)
    (hb : ∀ x ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), ((P.L:ℝ)^5)^Y.card * |k Y| ≤
      endCost P ε) (room : TerminalRoom A) {n : ℕ} (hc : Through A g m n) :
    EndGas T Λ (fun _ => zeroV A g m n) k (P.coeff*ε) (endCost P ε) := by
  refine ⟨⟨hr,hs,hd,fun _ => Jet.d2at_const _ _,fun Y _ => ?_,fun x hx => ?_,
    room.quarter,by norm_num⟩,fun _ _ => zeroV_le_through hc,hk,endCost_nonneg _ _,room.log⟩
  · rw [Jet.J_const,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (hb x hx)
  refine sum_le_sum fun Y _ => ?_
  have hv : zeroV A g m n ≤ Real.log 2 := (le_abs_self _).trans
    ((zeroV_le_through hc).trans (by linarith [room.log,endCost_nonneg P ε,Real.log_pos one_lt_two]))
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

lemma endK_le_through (room : Room A) {n : ℕ} (hc : Through A g m n) (ha : 29 ≤ a)
    (Y : Finset (Site a)) : |endK a A g m n Y| ≤ starCost a A g m n Y := by
  have hf := (torusK_uniform_through room hc ha).1 Y
  have ht := ne_top_of_le_ne_top hf.2 (zeroCost_le room.radii Y _ _)
  refine (Complex.abs_re_le_norm _).trans ((ENNReal.ofReal_le_iff_le_toReal ht).mp ?_)
  refine le_iSup_of_le 0 (le_iSup_of_le (Direction.zero (t_pos A).le Y) ?_)
  apply ENNReal.ofReal_le_ofReal
  simpa only [along,zero_smul,add_zero] using JetN.norm_le_Jn 9 (along (torusK A g m n a Y) 0 0) 0

theorem endGas_periodic_through (room : TerminalRoom A) {n : ℕ} (hc : Through A g m n) (ha : 29 ≤ a) :
    EndGas Adj univ (fun _ => zeroV A g m n) (endK a A g m n) (P.coeff*ε) (endCost P ε) := by
  have hu := (torusK_bounds_through room.toRoom hc ha).2
  refine endGas_of_sum_through adj_refl (fun _ _ => adj_symm) (fun x _ => degree _ x) ?_ ?_ room hc
  · intro X hx; simp [endK,torusK_supported A g m n X hx]
  intro x _
  have hh := hu.bound x
  unfold rootSum at hh
  refine le_trans (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left
    (endK_le_through room.toRoom hc ha Y) (by positivity)) ?_
  convert! hh using 1

end

/- Volume/TerminalValue 的有限前缀形式。 -/
section
open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS GasLog Cluster Polymer Extraction Ins Classical
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]

lemma endK_cast_through {n : ℕ} (hc : Through A g m n) :
    (fun X => (endK a A g m n X : ℂ)) = fun X => torusK A g m n a X 0 :=
  funext fun X => Complex.conj_eq_iff_re.mp (torusK_real_through hc X 0)

theorem terminal_eq_through {n : ℕ} (hc : Through A g m n) (X : Finset (Site a)) :
    (terminal a A g m n X : ℂ) =
      ratio (siteWeight a A g m n 0) (fun Y => torusK A g m n a Y 0) X := by
  have hv := funext (siteWeight_zero (a := a) A g m n)
  rw [terminal,endRatio,outside_empty,ratio,Z,hv,← endK_cast_through hc]
  simp only [outsideGas,gOut,gasOn,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_prod]

theorem terminal_ne_through (room : TerminalRoom A) {n : ℕ} (hc : Through A g m n) (ha : 29 ≤ a) :
    Z (siteWeight a A g m n 0) (fun Y => torusK A g m n a Y 0) ≠ 0 := by
  have hh := ((endGas_periodic_through room hc ha).formula (empty_subset _)).1
  rw [outside_empty] at hh
  rw [Z,funext (siteWeight_zero A g m n),← endK_cast_through hc]
  simpa only [gasOn,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
    using Complex.ofReal_ne_zero.mpr hh.ne'
local instance (priority := high) terminalEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem terminal_bounds_through (room : TerminalRoom A) {n : ℕ} (hc : Through A g m n)
    (ha : 29 ≤ a) (X : Finset (Site a)) :
    let r := terminal a A g m n
    0 < r X ∧ r X ≤ 2^X.card ∧
      |r X - 1| ≤ 2^X.card * (2/Real.log 2) * (P.coeff*ε + 6*endCost P ε) ∧
      ∀ (Y : Finset (Site a)) (d : ℕ), Disjoint X Y → Gap Adj univ X Y d →
        |r (X ∪ Y) - r X*r Y| ≤ 2^(X.card+Y.card) * (2/Real.log 2) * (6*endCost P ε/2^d) := by
  have H := endGas_periodic_through room hc ha
  obtain ⟨h₁,h₂,h₃⟩ := H.single (subset_univ X) (mul_nonneg P.coeff_pos.le A.S.small.range.1.le)
  exact ⟨h₁,h₂,h₃,fun Y d hd hg => H.connected (subset_univ X) (subset_univ Y) hd hg⟩

end
end
end ConformalPhi4.Volume
