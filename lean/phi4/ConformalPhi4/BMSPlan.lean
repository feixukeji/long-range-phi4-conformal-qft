import ConformalPhi4.BMSNoiseBasis

/-! B0 的依赖顺序。先固定调节子和两个强度下的 B2 常数，再选奇数 L。 -/
open MeasureTheory Filter Set Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC
noncomputable section

def insertCost (c G : ℝ) := 2^8 * (1 + G/c)

private theorem large_odd (m : ℕ) (K T X : ℝ) :
    ∃ L : ℕ, Odd L ∧ m ≤ L ∧ 65536 ≤ (L:ℝ) ∧ X ≤ (L:ℝ) ∧
      K * (L : ℝ)^(-(2/5):ℝ) ≤ (L:ℝ)^(-(1/4):ℝ)/8 ∧
      2^35 * T * (L:ℝ)^(-(7/10):ℝ) ≤ 1/2 ∧ 3 * (L:ℝ)^(-(2/5):ℝ) ≤ 1/2 := by
  have hn (t p : ℝ) (hp : 0 < p) : ∀ᶠ n : ℕ in atTop, t ≤ (n:ℝ)^p :=
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨n, hn'⟩ := eventually_atTop.1 ((eventually_ge_atTop m).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max X 65536))).and
    ((hn (8*K) (3/20) (by norm_num)).and
    ((hn (2*2^35*T) (7/10) (by norm_num)).and (hn 6 (2/5) (by norm_num))))))
  let L := 2*n+1
  obtain ⟨hm, hx, ha, hb, hc⟩ := hn' L (by unfold L; omega)
  obtain ⟨hx', hl⟩ := max_le_iff.mp hx
  have hp : 0 < (L:ℝ) := by linarith
  refine ⟨L, ⟨n,rfl⟩, hm, hl, hx', ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hp.le (2/5), Real.rpow_neg hp.le (1/4), ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hp _), div_mul_eq_mul_div,
      ← Real.rpow_neg hp.le, ← Real.rpow_add hp, show (-(1/4)+2/5:ℝ) = 3/20 by norm_num]
    linarith
  · rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    linarith
  · rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    linarith

variable {ρ : Mollifier R3}

/-- 这些量在取 ε 以前一次选定。 -/
structure Plan (N : NoiseBasis ρ) where
  A : ℝ
  κ : ℝ
  κ' : ℝ
  c : ℝ
  Kv : ℝ
  cw : ℝ
  K₀ : ℝ
  G : ℝ
  Gh : ℝ
  L : ℕ
  odd : Odd L
  CL : ℝ
  cL : ℝ
  es : ℝ
  er : ℝ
  emax : ℝ
  Ap : 0 < A
  κp : 0 < κ
  κ'p : 0 < κ'
  cp : 0 < c
  Kvp : 0 < Kv
  wp : 0 < cw
  kp : 0 < K₀
  Ghp : 0 < Gh
  Cp : 0 < CL
  clp : 0 < cL
  ep : 0 < emax
  cover : N.hi ≤ A
  amp : ∀ p : ℝ, p ∈ Icc 0 3 → 2 ≤ A * N.lo ^ p
  kern : 2*cw ≤ A
  vbound : Kv ≤ cw/8
  large : 65536 ≤ (L:ℝ)
  LK : (2 * (1 + ∫ y : R3, |ρ.toFun y|)) ^ 5 ≤ (L:ℝ)
  lin : K₀ * (L:ℝ)^(-(2/5):ℝ) ≤ (L:ℝ)^(-(1/4):ℝ)/8
  ins : 2^35 * insertCost c Gh * (L:ℝ)^(-(7/10):ℝ) ≤ 1/2
  reg : 3 * (L:ℝ)^(-(2/5):ℝ) ≤ 1/2
  qmax : (L:ℝ)^emax ≤ 2
  est : ∀ e ∈ Ioc 0 emax, ∀ g ∈ Ioc 0 (A*e), ∀ (D : CovarianceData N.K₁ 6 L e)
    (M : FluctuationLaw D),
    LocalEstimates N.K₁ K₀ Kv CL A κ κ' c (1/8) G 6 L (by decide) e g 0 D M ∧
    StepEstimates N.K₁ K₀ CL A κ κ' c cL es er 6 L (by decide) odd e g 0 ηB D M ∧
    ∃ k b, LocalEstimates N.K₁ k Kv b A (κ/2) κ' c (1/8) Gh 6 L (by decide) e g 0 D M

set_option maxHeartbeats 1500000 in
theorem exists_plan (H : BMSEstimates) (N : NoiseBasis ρ) : Nonempty (Plan N) := by
  obtain ⟨Kv,hv,hv'⟩ := H.estimates N.K₁ N.kp
  let cw := 8*Kv
  let A := max N.hi (max (2*cw) (2/N.lo^(3:ℝ)))
  have hw : 0 < cw := by unfold cw; positivity
  have hp : 0 < A := N.hi_pos.trans_le (le_max_left _ _)
  have ha (p : ℝ) (h : p ∈ Icc (0:ℝ) 3) : 2 ≤ A * N.lo ^ p := by
    have h3 : 2/N.lo^(3:ℝ) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos N.lo_pos _)).mp h3).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge N.lo_pos
        (min_le_left _ _) h.2) hp.le)
  obtain ⟨κ,hκ,hκ'⟩ := hv' 6 (by decide) A hp
  obtain ⟨a,ha',_,fa⟩ := hκ' κ ⟨hκ,le_rfl⟩
  obtain ⟨b,hb,_,fb⟩ := hκ' (κ/2) ⟨by linarith,by linarith⟩
  let k := min a b
  have hk : 0 < k := lt_min ha' hb
  obtain ⟨c₁,h₁,f₁⟩ := fa k ⟨hk,min_le_left _ _⟩
  obtain ⟨c₂,h₂,f₂⟩ := fb k ⟨hk,min_le_right _ _⟩
  let c := min c₁ c₂
  have hcp := lt_min h₁ h₂
  obtain ⟨K,hK,G,_,hG⟩ := f₁ c c hcp le_rfl (min_le_left _ _)
  obtain ⟨K',_,G',hp',hG'⟩ := f₂ c c hcp le_rfl (min_le_right _ _)
  obtain ⟨m,_,f⟩ := hG 0
  obtain ⟨n,_,f'⟩ := hG' 0
  obtain ⟨L,hL,hmn,hlarge,hLK,hlin,hins,hreg⟩ := large_odd (max m n) K
    (insertCost c (G' (1/8))) ((2 * (1 + ∫ y : R3, |ρ.toFun y|)) ^ 5)
  obtain ⟨CL,hCL,cL,hcL,es,_,er,_,F⟩ := f L hL (max_le_iff.mp hmn).1
  obtain ⟨CL',_,_,_,_,_,_,_,F'⟩ := f' L hL (max_le_iff.mp hmn).2
  have hη : ηB ∈ Icc (0:ℝ) (3/16) := by constructor <;> norm_num [ηB]
  obtain ⟨e,he,_,_,hq,E⟩ := F ηB hη
  obtain ⟨e',he',_,_,_,E'⟩ := F' ηB hη
  refine ⟨⟨A,κ,k,c,Kv,cw,K,G (1/8),G' (1/8),L,hL,CL,cL,es,er,min e e',
    hp,hκ,hk,hcp,hv,hw,hK,hp' _ (by norm_num),hCL,hcL,lt_min he he',
    le_max_left _ _, ha, (le_max_left _ _).trans (le_max_right _ _),
    by unfold cw; linarith, hlarge,hLK,hlin,hins,hreg,
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (L:ℝ)) (min_le_left _ _)).trans hq,
    ?_⟩⟩
  intro ε hε g hg D M
  have h := E ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ g hg c ⟨le_rfl,le_rfl⟩ D M
  have h' := E' ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ g hg c ⟨le_rfl,le_rfl⟩ D M
  exact ⟨h.1 _ (by norm_num), h.2, K', CL', h'.1 _ (by norm_num)⟩

end
end ConformalPhi4.BMS
