import ConformalPhi4.UV.Nine
import ConformalPhi4.WardPlans
import ConformalPhi4.Volume.Plans

/-! §8 同一场空间上同时取九阶、十阶估计。
κ、κ'、c、A 和标度均共用。两组分析常数可以不同。 -/
open MeasureTheory Filter Set Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ}

def TenAt (P : Plan N) (p : ℝ) : Prop :=
  ∃ K > 0, K * (P.L:ℝ)^(-(2/5):ℝ) ≤ (P.L:ℝ)^(-(1/4):ℝ)/8 ∧
    ∃ C > 0, ∃ b > 0, ∃ r > 0, ∃ R > 2, ∃ Kv > 0, ∃ G : ℝ → ℝ, ∃ e > 0,
    ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
      (∀ γ > 0, Order.LocalEstimates 10 N.K₁ K Kv C P.A P.κ P.κ' P.c γ (G γ)
        6 P.L (by decide) ε g p D M) ∧
      Order.StepEstimates 10 N.K₁ K C P.A P.κ P.κ' P.c b r R
        6 P.L (by decide) P.odd ε g p ηB D M

structure ComparisonPlan (P : Plan N) : Prop where
  w : P.atWeight 10
  w' : P.atWeight (10+4)
  base : TenAt P 0
  marked : TenAt P 10
  extracted : TenAt P (10+4)
  medium : Volume.Boosted P 27
  high : Volume.Boosted P 81
  enlarged : ∃ K C G, ∃ e > 0, ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
      LocalEstimates N.K₁ K P.Kv C P.A (10*P.κ) (10*P.κ') P.c (1/8) G
        6 P.L (by decide) ε g 0 D M

private theorem large_both (m : ℕ) (K T X : ℝ) :
    ∀ᶠ L : ℕ in atTop, m ≤ L ∧ 65536 ≤ (L:ℝ) ∧ X ≤ (L:ℝ) ∧
      K * (L : ℝ)^(-(2/5):ℝ) ≤ (L:ℝ)^(-(1/4):ℝ)/8 ∧
      2^35 * T * (L:ℝ)^(-(7/10):ℝ) ≤ 1/2 ∧ 3 * (L:ℝ)^(-(2/5):ℝ) ≤ 1/2 := by
  have hn (t p : ℝ) (hp : 0 < p) : ∀ᶠ n : ℕ in atTop, t ≤ (n:ℝ)^p :=
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨n, hn'⟩ := eventually_atTop.1 ((eventually_ge_atTop m).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max X 65536))).and
    ((hn (8*K) (3/20) (by norm_num)).and
    ((hn (2*2^35*T) (7/10) (by norm_num)).and (hn 6 (2/5) (by norm_num))))))
  refine eventually_atTop.mpr ⟨n,fun L hL => ?_⟩
  obtain ⟨hm,hx,ha,hb,hc⟩ := hn' L hL
  obtain ⟨hx', hl⟩ := max_le_iff.mp hx
  have hp : 0 < (L:ℝ) := by linarith
  refine ⟨hm, hl, hx', ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hp.le (2/5), Real.rpow_neg hp.le (1/4), ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hp _), div_mul_eq_mul_div,
      ← Real.rpow_neg hp.le, ← Real.rpow_add hp, show (-(1/4)+2/5:ℝ) = 3/20 by norm_num]
    linarith
  · rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    linarith
  · rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    linarith

theorem comparison_plans (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10)
    (N : NoiseBasis ρ) :
    ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧ ComparisonPlan P := by
  obtain ⟨Kv,hv,hv'⟩ := (bmsEstimatesOrder_nine_iff.mp H₉).estimates N.K₁ N.kp
  obtain ⟨V,hV,hV'⟩ := H₁₀.estimates N.K₁ N.kp
  let cw := 8*Kv
  let A := max N.hi (max (2*cw) (2/N.lo^(3:ℝ)))
  have hw : 0 < cw := by unfold cw; positivity
  have hp : 0 < A := N.hi_pos.trans_le (le_max_left _ _)
  have ha (p : ℝ) (h : p ∈ Icc (0:ℝ) 3) : 2 ≤ A * N.lo ^ p := by
    have h3 : 2/N.lo^(3:ℝ) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos N.lo_pos _)).mp h3).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge N.lo_pos
        (min_le_left _ _) h.2) hp.le)
  obtain ⟨x,hx,fx⟩ := hv' 6 (by decide) A hp
  obtain ⟨y,hy,fy⟩ := hV' 6 (by decide) A hp
  let κ := min (x/81) y
  have hκ : 0 < κ := lt_min (by positivity) hy
  have hx' : κ ≤ x/81 := min_le_left _ _
  obtain ⟨a,ha',_,fa⟩ := fx κ ⟨hκ,by linarith⟩
  obtain ⟨b,hb,_,fb⟩ := fx (κ/2) ⟨by linarith,by linarith⟩
  obtain ⟨d,hd,_,fd⟩ := fx (10*κ) ⟨by positivity,by linarith⟩
  obtain ⟨d₁,hd₁,_,fd₁⟩ := fx (27*κ) ⟨by positivity,by linarith⟩
  obtain ⟨d₂,hd₂,_,fd₂⟩ := fx (81*κ) ⟨by positivity,by linarith⟩
  obtain ⟨u,hu,_,fu⟩ := fy κ ⟨hκ,min_le_right _ _⟩
  let k := min (min a b) (min (min (d/10) u) (min (d₁/27) (d₂/81)))
  have hk : 0 < k := by positivity
  have hab : k ≤ min a b := min_le_left _ _
  have hdu : k ≤ min (d/10) u := (min_le_right ..).trans (min_le_left ..)
  have hdd : k ≤ min (d₁/27) (d₂/81) := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c₁,h₁,f₁⟩ := fa k ⟨hk,hab.trans (min_le_left _ _)⟩
  obtain ⟨c₂,h₂,f₂⟩ := fb k ⟨hk,hab.trans (min_le_right _ _)⟩
  obtain ⟨c₃,h₃,f₃⟩ := fd (10*k) ⟨by positivity,by linarith [(le_min_iff.mp hdu).1]⟩
  obtain ⟨c₄,h₄,f₄⟩ := fu k ⟨hk,hdu.trans (min_le_right _ _)⟩
  obtain ⟨c₅,h₅,f₅⟩ := fd₁ (27*k) ⟨by positivity,by linarith [(le_min_iff.mp hdd).1]⟩
  obtain ⟨c₆,h₆,f₆⟩ := fd₂ (81*k) ⟨by positivity,by linarith [(le_min_iff.mp hdd).2]⟩
  let c := min (min c₁ c₂) (min (min c₃ c₄) (min c₅ c₆))
  have hcp : 0 < c := by positivity
  have h34 : c ≤ min c₃ c₄ := (min_le_right ..).trans (min_le_left ..)
  have h56 : c ≤ min c₅ c₆ := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨K,hK,G,_,hG⟩ := f₁ c c hcp le_rfl ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨K',_,G',hp',hG'⟩ := f₂ c c hcp le_rfl ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨K₃,_,G₃,_,hG₃⟩ := f₃ c c hcp le_rfl (h34.trans (min_le_left _ _))
  obtain ⟨K₄,hK₄,G₄,_,hG₄⟩ := f₄ c c hcp le_rfl (h34.trans (min_le_right _ _))
  obtain ⟨K₅,_,G₅,_,hG₅⟩ := f₅ c c hcp le_rfl (h56.trans (min_le_left _ _))
  obtain ⟨K₆,_,G₆,_,hG₆⟩ := f₆ c c hcp le_rfl (h56.trans (min_le_right _ _))
  obtain ⟨r₅,_,fr₅⟩ := hG₅ 0
  obtain ⟨r₆,_,fr₆⟩ := hG₆ 0
  obtain ⟨m,_,f⟩ := hG 0
  obtain ⟨n,_,f'⟩ := hG' 0
  obtain ⟨r,_,fr⟩ := hG₃ 0
  obtain ⟨m₁,_,f₁⟩ := hG 10
  obtain ⟨m₂,_,f₂⟩ := hG (10+4)
  obtain ⟨n₀,_,u₀⟩ := hG₄ 0
  obtain ⟨n₁,_,u₁⟩ := hG₄ 10
  obtain ⟨n₂,_,u₂⟩ := hG₄ (10+4)
  have hbig := large_both (max m n) K (insertCost c (G' (1/8)))
    ((2 * (1 + ∫ y : R3, |ρ.toFun y|)) ^ 5)
  filter_upwards [hbig,large_both n₀ K₄ 1 1,eventually_ge_atTop r,eventually_ge_atTop m₁,
    eventually_ge_atTop m₂,eventually_ge_atTop n₁,eventually_ge_atTop n₂,
    eventually_ge_atTop r₅,eventually_ge_atTop r₆]
    with L hl hl' hr hm₁ hm₂ hn₁ hn₂ hr₅ hr₆ ho
  obtain ⟨hmn,hlarge,hLK,hlin,hins,hreg⟩ := hl
  have hη : ηB ∈ Icc (0:ℝ) (3/16) := by constructor <;> norm_num [ηB]
  obtain ⟨CL,hCL,cL,hcL,es,_,er,_,F⟩ := f L ho (max_le_iff.mp hmn).1
  obtain ⟨CL',_,_,_,_,_,_,_,F'⟩ := f' L ho (max_le_iff.mp hmn).2
  obtain ⟨e,he,_,_,hq,E⟩ := F ηB hη
  obtain ⟨e',he',_,_,_,E'⟩ := F' ηB hη
  have base : ∀ ε ∈ Ioc 0 (min e e'), ∀ g ∈ Ioc 0 (A*ε),
      ∀ (D : CovarianceData N.K₁ 6 L ε) (M : FluctuationLaw D),
      LocalEstimates N.K₁ K Kv CL A κ k c (1/8) (G (1/8)) 6 L (by decide) ε g 0 D M ∧
      StepEstimates N.K₁ K CL A κ k c cL es er 6 L (by decide) ho ε g 0 ηB D M ∧
      ∃ a b, LocalEstimates N.K₁ a Kv b A (κ/2) k c (1/8) (G' (1/8)) 6 L (by decide) ε g 0 D M := by
    intro ε hε g hg D M
    have hs := E ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ g hg c ⟨le_rfl,le_rfl⟩ D M
    have hs' := E' ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨hs.1 _ (by norm_num),hs.2,K',CL',hs'.1 _ (by norm_num)⟩
  let P : Plan N := ⟨A,κ,k,c,Kv,cw,K,G (1/8),G' (1/8),L,ho,CL,cL,es,er,min e e',
    hp,hκ,hk,hcp,hv,hw,hK,hp' _ (by norm_num),hCL,hcL,lt_min he he',
    le_max_left _ _, ha, (le_max_left _ _).trans (le_max_right _ _),
    by unfold cw; linarith,hlarge,hLK,hlin,hins,hreg,
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (L:ℝ)) (min_le_left _ _)).trans hq,
    base⟩
  refine ⟨P,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := f₁ L ho hm₁
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨B,hB,b,hb,t,ht,R,hR,ep,hep,fun ε hε g hg D M => ?_⟩
    have he' := E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨he'.1 _ (by norm_num : (0:ℝ)<1/8),he'.2⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := f₂ L ho hm₂
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨B,hB,b,hb,t,ht,R,hR,ep,hep,fun ε hε g hg D M => ?_⟩
    have he' := E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨he'.1 _ (by norm_num : (0:ℝ)<1/8),he'.2⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := u₀ L ho hl'.1
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨K₄,hK₄,hl'.2.2.2.1,B,hB,b,hb,t,ht,R,hR,V,hV,G₄,ep,hep,
      fun ε hε g hg D M => E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := u₁ L ho hn₁
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨K₄,hK₄,hl'.2.2.2.1,B,hB,b,hb,t,ht,R,hR,V,hV,G₄,ep,hep,
      fun ε hε g hg D M => E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := u₂ L ho hn₂
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨K₄,hK₄,hl'.2.2.2.1,B,hB,b,hb,t,ht,R,hR,V,hV,G₄,ep,hep,
      fun ε hε g hg D M => E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M⟩
  · obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := fr₅ L ho hr₅
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨K₅,B,G₅ (1/8),ep,hep,fun ε hε g hg D M =>
      (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)⟩
  · obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := fr₆ L ho hr₆
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨K₆,B,G₆ (1/8),ep,hep,fun ε hε g hg D M =>
      (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)⟩
  · obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := fr L ho hr
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨K₃,B,G₃ (1/8),ep,hep,fun ε hε g hg D M =>
      (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)⟩

end
end ConformalPhi4.BMS
