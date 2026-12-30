import ConformalPhi4.Volume.Interface

/-! Joint selection for the projection estimates and the finite-volume interface.
The two additional predicates unfold to Plan.doubleAt and Plan.sourceAt
in the marked-activity project. -/
open MeasureTheory Filter Set Topology
namespace ConformalPhi4.Volume
open Flow Flow.FC BMS
noncomputable section
open private large_steps from ConformalPhi4.Volume.Plans
variable {ρ : Mollifier R3}

def doubleEstimate {N : NoiseBasis ρ} (P : Plan N) (p K : ℝ) : Prop :=
  ∃ B > 0, ∃ b > 0, ∃ t > 0, ∃ R > 2, ∃ e > 0, ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
    (∃ G, LocalEstimates N.K₁ K P.Kv B P.A (2*P.κ) P.κ' P.c (1/8) G
      6 P.L (by decide) ε g p D M) ∧
    StepEstimates N.K₁ K B P.A (2*P.κ) P.κ' P.c b t R 6 P.L (by decide) P.odd ε g p ηB D M

/-- B1 at the intensity needed after Cauchy–Schwarz with a displaced mark. -/
def sourceEstimateAt {N : NoiseBasis ρ} (P : Plan N) : Prop :=
  ∃ K B G, ∃ e > 0, ∀ ε ∈ Ioc 0 e, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
    LocalEstimates N.K₁ K P.Kv B P.A (4*P.κ) (2*P.κ') P.c (1/8) G
      6 P.L (by decide) ε g 0 D M

set_option maxHeartbeats 2600000 in
theorem shared_plans (p : ℝ) (H : BMSEstimates) (N : NoiseBasis ρ) :
    ∃ K > 0, ∃ K₂ > 0, ∃ K₃ > 0,
      ∃ κ₁ κ₂ c₀ A₀ G₀ G₁ : ℝ, ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      P.κ = κ₁ ∧ P.κ' = κ₂ ∧ P.c = c₀ ∧ P.A = A₀ ∧ P.G = G₀ ∧ P.Gh = G₁ ∧
      sourceEstimateAt P ∧ P.atWeight (p+1) ∧ P.atWeight (p+5) ∧
      P.K₀ = K ∧ doubleEstimate P (p+4) K₂ ∧ P.atWeight p ∧ P.atWeight (p+4) ∧
      Boosted P 27 ∧ Boosted P 81 ∧ (∀ D : DCutoff, Limit.Input D P) ∧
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
  let κ := κ₀/81
  have hκ : 0 < κ := by unfold κ; positivity
  have heq : 81*κ = κ₀ := by unfold κ; ring
  obtain ⟨a,ha',_,fa⟩ := hκ' κ ⟨hκ,by linarith⟩
  obtain ⟨d,hd,_,fd⟩ := hκ' (2*κ) ⟨mul_pos two_pos hκ,by linarith⟩
  obtain ⟨d₄,hd₄,_,fd₄⟩ := hκ' (4*κ) ⟨by positivity,by linarith⟩
  obtain ⟨b,hb,_,fb⟩ := hκ' (κ/2) ⟨by linarith,by linarith⟩
  obtain ⟨u,hu,_,fu⟩ := hκ' (27*κ) ⟨by positivity,by linarith⟩
  obtain ⟨v,hv₁,_,fv⟩ := hκ' (81*κ) ⟨by positivity,heq.le⟩
  let k := min (min (min a b) (min d (d₄/2))) (min (u/27) (v/81))
  have hk : 0 < k := by unfold k; positivity
  have hab : k ≤ min a b := (min_le_left _ _).trans (min_le_left _ _)
  have hdd : k ≤ min d (d₄/2) := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨c₄,h₄,f₄⟩ := fd k ⟨hk,hdd.trans (min_le_left _ _)⟩
  obtain ⟨c₅,h₅,f₅⟩ := fd₄ (2*k) ⟨mul_pos two_pos hk,by linarith [(le_min_iff.mp hdd).2]⟩
  obtain ⟨c₁,h₁,f₁⟩ := fa k ⟨hk,hab.trans (min_le_left _ _)⟩
  obtain ⟨c₂,h₂,f₂⟩ := fb k ⟨hk,hab.trans (min_le_right _ _)⟩
  obtain ⟨c₃,h₃,f₃⟩ := fb (k/2) ⟨half_pos hk,(half_le_self hk.le).trans (hab.trans (min_le_right _ _))⟩
  have hku : k ≤ u/27 := (min_le_right _ _).trans (min_le_left _ _)
  have hkv : k ≤ v/81 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cu,hcu,Eu⟩ := fu (27*k) ⟨by positivity,by linarith⟩
  obtain ⟨cv,hcv,Ev⟩ := fv (81*k) ⟨by positivity,by linarith⟩
  let c := min (min (min c₁ c₂) (min (min c₃ c₄) c₅)) (min cu cv)
  have hcp : 0 < c := by unfold c; positivity
  have hcd₅ : c ≤ min (min c₃ c₄) c₅ := (min_le_left _ _).trans (min_le_right _ _)
  have hbase : c ≤ min c₁ c₂ := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨Ku,_,Gu,_,hGu⟩ := Eu c c hcp le_rfl ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨Kv',_,Gv,_,hGv⟩ := Ev c c hcp le_rfl ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨mu,_,Fu⟩ := hGu 0
  obtain ⟨mv,_,Fv⟩ := hGv 0
  have hcd := hcd₅.trans (min_le_left _ _)
  obtain ⟨K₅,_,G₅,_,hG₅⟩ := f₅ c c hcp le_rfl (hcd₅.trans (min_le_right _ _))
  obtain ⟨m₅,_,f₅'⟩ := hG₅ 0
  obtain ⟨K₂,hK₂,_,_,hG₂⟩ := f₄ c c hcp le_rfl (hcd.trans (min_le_right _ _))
  obtain ⟨m₂,_,f₂'⟩ := hG₂ (p+4)
  obtain ⟨K,hK,G,_,hG⟩  := f₁ c c hcp le_rfl (hbase.trans (min_le_left _ _))
  obtain ⟨K',_,G',hp',hG'⟩ := f₂ c c hcp le_rfl (hbase.trans (min_le_right _ _))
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
    eventually_ge_atTop mr,eventually_ge_atTop ms,eventually_ge_atTop mu,eventually_ge_atTop mv] with L hL' hm₂ hm₅ hmr hms hmu hmv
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
  have hu' : Boosted P 27 := by
    obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := Fu L hL hmu
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨Ku,B,Gu (1/8),ep,hep,fun ε hε g hg D M =>
      (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)⟩
  have hv' : Boosted P 81 := by
    obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := Fv L hL hmv
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨Kv',B,Gv (1/8),ep,hep,fun ε hε g hg D M =>
      (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)⟩
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,?_,?_,?_,hu',hv',limit_input hu' hv',CL₃,G₃ (1/8),e₃,he₃,?_⟩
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

end
end ConformalPhi4.Volume
