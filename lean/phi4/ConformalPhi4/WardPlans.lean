import ConformalPhi4.BMSCriticalFamily

/-! §9 外源估计的参数次序。为零场的 Cauchy–Schwarz 估计另在 (κ/2,κ'/2) 调用 B0。
参数对每个充分大的奇数 L 都可选择。 -/

open MeasureTheory Filter Set Topology
namespace ConformalPhi4.BMS
open Flow Flow.FC
noncomputable section

private theorem large_steps (m : ℕ) (K T X : ℝ) :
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

variable {ρ : Mollifier R3}

/-- The additional B9 and B11 estimates use the same parameters as the bulk flow. -/
def Plan.atWeight {N : NoiseBasis ρ} (P : Plan N) (p : ℝ) : Prop :=
  ∃ B > 0, ∃ b > 0, ∃ t > 0, ∃ R > 2, ∃ e > 0, ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
    LocalEstimates N.K₁ P.K₀ P.Kv B P.A P.κ P.κ' P.c (1/8) P.G
      6 P.L (by decide) ε g p D M ∧
    StepEstimates N.K₁ P.K₀ B P.A P.κ P.κ' P.c b t R 6 P.L (by decide) P.odd ε g p ηB D M

def Plan.doubleAt {N : NoiseBasis ρ} (P : Plan N) (p K : ℝ) : Prop :=
  ∃ B > 0, ∃ b > 0, ∃ t > 0, ∃ R > 2, ∃ e > 0, ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
    (∃ G, LocalEstimates N.K₁ K P.Kv B P.A (2*P.κ) P.κ' P.c (1/8) G
      6 P.L (by decide) ε g p D M) ∧
    StepEstimates N.K₁ K B P.A (2*P.κ) P.κ' P.c b t R 6 P.L (by decide) P.odd ε g p ηB D M

/-- B1 at the intensity needed after Cauchy–Schwarz with a displaced mark. -/
def Plan.sourceAt {N : NoiseBasis ρ} (P : Plan N) : Prop :=
  ∃ K B G, ∃ e > 0, ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
    LocalEstimates N.K₁ K P.Kv B P.A (4*P.κ) (2*P.κ') P.c (1/8) G
      6 P.L (by decide) ε g 0 D M

set_option maxHeartbeats 2600000 in
theorem ward_plans_projection (p : ℝ) (H : BMSEstimates) (N : NoiseBasis ρ) :
    ∃ K > 0, ∃ K₂ > 0, ∃ K₃ > 0,
      ∃ κ₁ κ₂ c₀ A₀ G₀ G₁ : ℝ, ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      P.κ = κ₁ ∧ P.κ' = κ₂ ∧ P.c = c₀ ∧ P.A = A₀ ∧ P.G = G₀ ∧ P.Gh = G₁ ∧
      P.sourceAt ∧ P.atWeight (p+1) ∧ P.atWeight (p+5) ∧
      P.K₀ = K ∧ P.doubleAt (p+4) K₂ ∧ P.atWeight p ∧ P.atWeight (p+4) ∧
      ∃ CL₃ G₃ : ℝ, ∃ e₃ > 0, ∀ ε ∈ Ioc 0 e₃, ∀ g ∈ Ioc 0 (P.A*ε),
        ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
        LocalEstimates N.K₁ K₃ P.Kv CL₃ P.A (P.κ/2) (P.κ'/2) P.c (1/8) G₃
          6 P.L (by decide) ε g 0 D M := by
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
  obtain ⟨κ₀,hκ₀,hκ'⟩ := hv' 6 (by decide) A hp
  let κ := κ₀/4
  have hκ : 0 < κ := by unfold κ; positivity
  have heq : 4*κ = κ₀ := by unfold κ; ring
  obtain ⟨a,ha',_,fa⟩ := hκ' κ ⟨hκ,by linarith⟩
  obtain ⟨d,hd,_,fd⟩ := hκ' (2*κ) ⟨mul_pos two_pos hκ,by linarith⟩
  obtain ⟨d₄,hd₄,_,fd₄⟩ := hκ' (4*κ) ⟨by positivity,heq.le⟩
  obtain ⟨b,hb,_,fb⟩ := hκ' (κ/2) ⟨by linarith,by linarith⟩
  let k := min (min a b) (min d (d₄/2))
  have hk : 0 < k := lt_min (lt_min ha' hb) (lt_min hd (half_pos hd₄))
  have hab : k ≤ min a b := min_le_left _ _
  have hdd : k ≤ min d (d₄/2) := min_le_right _ _
  obtain ⟨c₄,h₄,f₄⟩ := fd k ⟨hk,hdd.trans (min_le_left _ _)⟩
  obtain ⟨c₅,h₅,f₅⟩ := fd₄ (2*k) ⟨mul_pos two_pos hk,by linarith [(le_min_iff.mp hdd).2]⟩
  obtain ⟨c₁,h₁,f₁⟩ := fa k ⟨hk,hab.trans (min_le_left _ _)⟩
  obtain ⟨c₂,h₂,f₂⟩ := fb k ⟨hk,hab.trans (min_le_right _ _)⟩
  obtain ⟨c₃,h₃,f₃⟩ := fb (k/2) ⟨half_pos hk,(half_le_self hk.le).trans (hab.trans (min_le_right _ _))⟩
  let c := min (min c₁ c₂) (min (min c₃ c₄) c₅)
  have hcp := lt_min (lt_min h₁ h₂) (lt_min (lt_min h₃ h₄) h₅)
  have hcd₅ : c ≤ min (min c₃ c₄) c₅ := min_le_right _ _
  have hcd := hcd₅.trans (min_le_left _ _)
  obtain ⟨K₅,_,G₅,_,hG₅⟩ := f₅ c c hcp le_rfl (hcd₅.trans (min_le_right _ _))
  obtain ⟨m₅,_,f₅'⟩ := hG₅ 0
  obtain ⟨K₂,hK₂,_,_,hG₂⟩ := f₄ c c hcp le_rfl (hcd.trans (min_le_right _ _))
  obtain ⟨m₂,_,f₂'⟩ := hG₂ (p+4)
  obtain ⟨K,hK,G,_,hG⟩  := f₁ c c hcp le_rfl ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨K',_,G',hp',hG'⟩ := f₂ c c hcp le_rfl ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨K₃,hK₃,G₃,_,hG₃⟩ := f₃ c c hcp le_rfl (hcd.trans (min_le_left _ _))
  obtain ⟨m,_,f⟩ := hG 0
  obtain ⟨n,_,f'⟩ := hG' 0
  obtain ⟨m₃,_,f₃'⟩ := hG₃ 0
  obtain ⟨mp,_,fp⟩ := hG p
  obtain ⟨mq,_,fq⟩ := hG (p+4)
  obtain ⟨mr,_,fr⟩ := hG (p+1)
  obtain ⟨ms,_,fs⟩ := hG (p+5)
  refine ⟨K,hK,K₂,hK₂,K₃,hK₃,κ,k,c,A,G (1/8),G' (1/8),?_⟩
  have hbig := large_steps (max (max (max m n) m₃) (max mp mq)) K
    (insertCost c (G' (1/8))) ((2 * (1 + ∫ y : R3, |ρ.toFun y|)) ^ 5)
  filter_upwards [hbig,eventually_ge_atTop m₂,eventually_ge_atTop m₅,
    eventually_ge_atTop mr,eventually_ge_atTop ms] with L hL' hm₂ hm₅ hmr hms
  intro hL
  obtain ⟨hAll,hlarge,hLK,hlin,hins,hreg⟩ := hL'
  obtain ⟨hmn',hpq⟩ := max_le_iff.mp hAll
  obtain ⟨hmn,hm₃⟩ := max_le_iff.mp hmn'
  obtain ⟨CL,hCL,cL,hcL,es,_,er,_,F⟩ := f L hL (max_le_iff.mp hmn).1
  obtain ⟨CL',_,_,_,_,_,_,_,F'⟩ := f' L hL (max_le_iff.mp hmn).2
  obtain ⟨CL₃,_,_,_,_,_,_,_,F₃⟩ := f₃' L hL hm₃
  have hη : ηB ∈ Icc (0:ℝ) (3/16) := by constructor <;> norm_num [ηB]
  obtain ⟨e,he,_,_,hq,E⟩ := F ηB hη
  obtain ⟨e',he',_,_,_,E'⟩ := F' ηB hη
  obtain ⟨e₃,he₃,_,_,_,E₃⟩ := F₃ ηB hη
  have base : ∀ ε ∈ Ioc 0 (min e e'), ∀ g ∈ Ioc 0 (A*ε),
      ∀ (D : CovarianceData N.K₁ 6 L ε) (M : FluctuationLaw D),
      LocalEstimates N.K₁ K Kv CL A κ k c (1/8) (G (1/8)) 6 L (by decide) ε g 0 D M ∧
      StepEstimates N.K₁ K CL A κ k c cL es er 6 L (by decide) hL ε g 0 ηB D M ∧
      ∃ a b, LocalEstimates N.K₁ a Kv b A (κ/2) k c (1/8) (G' (1/8)) 6 L (by decide) ε g 0 D M := by
    intro ε hε g hg D M
    have hs := E ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ g hg c ⟨le_rfl,le_rfl⟩ D M
    have hs' := E' ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨hs.1 _ (by norm_num), hs.2, K', CL', hs'.1 _ (by norm_num)⟩
  let P : Plan N := ⟨A,κ,k,c,Kv,cw,K,G (1/8),G' (1/8),L,hL,CL,cL,es,er,min e e',
    hp,hκ,hk,hcp,hv,hw,hK,hp' _ (by norm_num),hCL,hcL,lt_min he he',
    le_max_left _ _, ha, (le_max_left _ _).trans (le_max_right _ _),
    by unfold cw; linarith, hlarge,hLK,hlin,hins,hreg,
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (L:ℝ)) (min_le_left _ _)).trans hq,
    base⟩
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,?_,?_,?_,CL₃,G₃ (1/8),e₃,he₃,?_⟩
  · obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := f₅' L hL hm₅
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨K₅,B,G₅ (1/8),ep,hep,fun ε hε g hg D M => ?_⟩
    exact (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := fr L hL hmr
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨B,hB,b,hb,t,ht,R,hR,ep,hep,fun ε hε g hg D M => ?_⟩
    have E₄ := E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨E₄.1 _ (by norm_num : (0:ℝ)<1/8),E₄.2⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := fs L hL hms
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨B,hB,b,hb,t,ht,R,hR,ep,hep,fun ε hε g hg D M => ?_⟩
    have E₄ := E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨E₄.1 _ (by norm_num : (0:ℝ)<1/8),E₄.2⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := f₂' L hL hm₂
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨B,hB,b,hb,t,ht,R,hR,ep,hep,fun ε hε g hg D M => ?_⟩
    have E₄ := E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨⟨_,E₄.1 _ (by norm_num : (0:ℝ)<1/8)⟩,E₄.2⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := fp L hL (max_le_iff.mp hpq).1
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨B,hB,b,hb,t,ht,R,hR,ep,hep,fun ε hε g hg D M => ?_⟩
    have E₄ := E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨E₄.1 _ (by norm_num : (0:ℝ)<1/8),E₄.2⟩
  · obtain ⟨B,hB,b,hb,t,ht,R,hR,E₁⟩ := fq L hL (max_le_iff.mp hpq).2
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    refine ⟨B,hB,b,hb,t,ht,R,hR,ep,hep,fun ε hε g hg D M => ?_⟩
    have E₄ := E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M
    exact ⟨E₄.1 _ (by norm_num : (0:ℝ)<1/8),E₄.2⟩
  intro ε hε g hg D M
  exact (E₃ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)

theorem ward_plans_uniform (p : ℝ) (H : BMSEstimates) (N : NoiseBasis ρ) :
    ∃ K > 0, ∃ K₂ > 0, ∃ K₃ > 0, ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      P.K₀ = K ∧ P.doubleAt (p+4) K₂ ∧ P.atWeight p ∧ P.atWeight (p+4) ∧
      ∃ CL₃ G₃ : ℝ, ∃ e₃ > 0, ∀ ε ∈ Ioc 0 e₃, ∀ g ∈ Ioc 0 (P.A*ε),
        ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
        LocalEstimates N.K₁ K₃ P.Kv CL₃ P.A (P.κ/2) (P.κ'/2) P.c (1/8) G₃
          6 P.L (by decide) ε g 0 D M := by
  obtain ⟨K,hK,K₂,hK₂,K₃,hK₃,_,_,_,_,_,_,h⟩ := ward_plans_projection p H N
  refine ⟨K,hK,K₂,hK₂,K₃,hK₃,?_⟩
  filter_upwards [h] with L hL ho
  obtain ⟨P,he,_,_,_,_,_,_,_,_,_,hP⟩ := hL ho
  exact ⟨P,he,hP⟩

theorem ward_plans_weights (p : ℝ) (H : BMSEstimates) (N : NoiseBasis ρ) :
    ∃ K₃ > 0, ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      P.atWeight p ∧ P.atWeight (p+4) ∧
      ∃ CL₃ G₃ : ℝ, ∃ e₃ > 0, ∀ ε ∈ Ioc 0 e₃, ∀ g ∈ Ioc 0 (P.A*ε),
        ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
        LocalEstimates N.K₁ K₃ P.Kv CL₃ P.A (P.κ/2) (P.κ'/2) P.c (1/8) G₃
          6 P.L (by decide) ε g 0 D M := by
  obtain ⟨_,_,_,_,K₃,hK₃,h⟩ := ward_plans_uniform p H N
  refine ⟨K₃,hK₃,?_⟩
  filter_upwards [h] with L hL ho
  obtain ⟨P,he,_,_,hP⟩ := hL ho
  exact ⟨P,he,hP⟩

theorem ward_plans (H : BMSEstimates) (N : NoiseBasis ρ) :
    ∃ K₃ > 0, ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      ∃ CL₃ G₃ : ℝ, ∃ e₃ > 0, ∀ ε ∈ Ioc 0 e₃, ∀ g ∈ Ioc 0 (P.A*ε),
        ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
        LocalEstimates N.K₁ K₃ P.Kv CL₃ P.A (P.κ/2) (P.κ'/2) P.c (1/8) G₃
          6 P.L (by decide) ε g 0 D M := by
  obtain ⟨K,hK,h⟩ := ward_plans_weights 10 H N
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with L hL ho
  obtain ⟨P,he,_,_,hP⟩ := hL ho
  exact ⟨P,he,hP⟩

end
end ConformalPhi4.BMS
