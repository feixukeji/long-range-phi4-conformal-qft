import ConformalPhi4.BMS.Remainder
import ConformalPhi4.BMS.Fluctuation
import ConformalPhi4.BMS.Analytic
import ConformalPhi4.BMS.Regularity
import ConformalPhi4.BMS.Stability
import ConformalPhi4.BMS.Extraction
import ConformalPhi4.BMS.Local
import ConformalPhi4.UV.Nine

/-! 附录 A，一步估计的统一取参。对九阶和十阶使用同一个证明。
先取 K₁ 所确定的核界；收缩常数在选 L 之前固定，所有小耦合条件
都通过缩小最后的 ε 上界满足。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical GaussianSquare
noncomputable section

private lemma threshold {L : ℕ} {A b e : ℝ} (hl : 1 ≤ L) (ha : 0 < A) (hb : 0 < b)
    (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/5 ∧ t ≤ e ∧ A*t ≤ b ∧ (L:ℝ)^t ≤ 4/3 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have h : Continuous (fun t : ℝ => (L:ℝ)^t) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hp.ne')
  have ht : Tendsto (fun t : ℝ => (L:ℝ)^t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1/5 ∧ t ≤ e ∧ A*t ≤ b ∧ (L:ℝ)^t ≤ 4/3 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/5)),eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds he),eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (div_pos hb ha)),
      ht.eventually_le_const (by norm_num : (1:ℝ)<4/3)] with t h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,(le_div_iff₀' ha).mp h₄,h₅⟩
  exact H.exists

private lemma extract_enlarge {a b c d : ℝ} {t r : ℝ≥0∞} (ha : a ≤ b) (hc : c ≤ d)
    {R : ℝ} (hr : 0 < R)
    (h : r ≤ ENNReal.ofReal a * (t + ENNReal.ofReal (c/R))) :
    r ≤ ENNReal.ofReal b * (t + ENNReal.ofReal (d/R)) :=
  h.trans (mul_le_mul (ENNReal.ofReal_le_ofReal ha)
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hc hr.le)))
      zero_le zero_le)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem bmsEstimatesOrder (n : ℕ) (hn : 9 ≤ n) : BMSEstimatesOrder n := by
  constructor
  intro K₁ h₁
  obtain ⟨Kᵥ,hv,loc⟩ := Order.local_uniform n K₁ h₁
  refine ⟨Kᵥ,hv,?_⟩
  intro σ hs A ha
  have hbud := budget_pos h₁ σ
  refine ⟨budget K₁ σ / 10,by positivity,?_⟩
  intro κ hk
  have hκ := hk.1
  have hκb : 10*κ ≤ budget K₁ σ := by linarith [hk.2]
  refine ⟨κ,hκ,le_rfl,?_⟩
  intro κ' hk'
  obtain ⟨c₁,hc₁,localEst⟩ := loc σ hs A ha κ κ' hκ (by linarith) hk'
  obtain ⟨c₂,hc₂,stable⟩ := Order.stability_uniform hn hs h₁ ha hκ hk'
  obtain ⟨c₃,hc₃,rem⟩ := Order.remainder_uniform hn hs h₁ ha hκ hk' hκb Kᵥ
  refine ⟨min c₁ (min c₂ c₃),by positivity,?_⟩
  intro cmin ctop hmin _ htop
  obtain ⟨K,hK,Kγ,hγ,hlocal⟩ := localEst cmin hmin
  have hG := hγ (1/8) (by norm_num)
  obtain ⟨Ke,hKe,hExt⟩ := Order.extraction_uniform n
  obtain ⟨Kb,hKb,hCoef⟩ := Order.coefficients_uniform hn h₁ hK ha hmin
  obtain ⟨Kr,hKr,Lr,hLr,hRem⟩ := rem cmin K (Kγ (1/8)) hmin hK hG
  let K₀ := max (max K Ke) (max Kb Kr)
  have hK₀ : 0 < K₀ := hK.trans_le ((le_max_left ..).trans (le_max_left ..))
  have hbig : K ≤ K₀ ∧ Ke ≤ K₀ ∧ Kb ≤ K₀ ∧ Kr ≤ K₀ := by unfold K₀; simp
  refine ⟨K₀,hK₀,Kγ,hγ,?_⟩
  intro p
  obtain ⟨Lf,_,hf⟩ := Order.fluctuation_uniform n p
  obtain ⟨Le,_,he⟩ := hExt p
  refine ⟨max Lr (max Lf Le),by omega,?_⟩
  intro L ho hL
  have hL' : 180 ≤ L := by omega
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  obtain ⟨Cf,hCf,bf,hbf,fl⟩ := hf L ho (by omega)
  obtain ⟨Ce,hCe,es,hes,er,her,ex⟩ := he L ho (by omega)
  obtain ⟨Cb,hCb,db,hdb,coef⟩ := hCoef L ho (by omega)
  obtain ⟨Cr,hCr,dr,hdr,rm⟩ := hRem L ho (by omega)
  obtain ⟨Cp,hCp,ep,hep,_,_,_,lp⟩ := hlocal p L ho.pos
  obtain ⟨Cz,hCz,ez,hez,_,_,_,lz⟩ := hlocal 0 L ho.pos
  obtain ⟨bs,hbs,st⟩ := stable cmin K hmin hK L ho hL'
  let cₗ := min bf bs
  have hcₗ : 0 < cₗ := lt_min hbf hbs
  obtain ⟨ds,hds,stab⟩ := st cₗ er hcₗ (min_le_right ..) her
  let Cₗ := max (max (max Cf Ce) (max Cb Cr)) (max Cp Cz)
  have hcap : Cf ≤ Cₗ ∧ Ce ≤ Cₗ ∧ Cb ≤ Cₗ ∧ Cr ≤ Cₗ ∧ Cp ≤ Cₗ ∧ Cz ≤ Cₗ := by
    unfold Cₗ
    simp
  obtain ⟨hF,hE,hB,hR,hP,hZ⟩ := hcap
  have hC := hCf.trans_le hF
  refine ⟨Cₗ,hC,cₗ,hcₗ,es,hes,er,her,?_⟩
  intro η hη
  obtain ⟨e,hep',he₁,he₂,he₃,he₄⟩ := threshold (L := L) ho.pos ha
    (by positivity : 0 < min (min db dr) (min ds 1)) (by positivity : 0 < min ep ez)
  rw [le_min_iff] at he₂
  simp only [le_min_iff] at he₃
  refine ⟨e,hep',by linarith,he₃.2.2,by linarith,?_⟩
  intro ε hε d hd c hc D M hσ
  have hε' : ε ∈ Set.Ioc (0:ℝ) (1/5) := ⟨hε.1,hε.2.trans he₁⟩
  have hLe := (Real.rpow_le_rpow_of_exponent_le hl hε.2).trans he₄
  have hLe' : (L:ℝ)^ε ≤ 2 := by linarith
  have hde := hd.2.trans (mul_le_mul_of_nonneg_left hε.2 ha.le)
  have hd' : d ∈ Set.Ioc (0:ℝ) 1 := ⟨hd.1,hde.trans he₃.2.2⟩
  have hcp := hmin.trans_le hc.1
  have hcc := hc.2.trans htop
  simp only [le_min_iff] at hcc
  have H := lp ε ⟨hε.1,hε.2.trans he₂.1⟩ d hd c ⟨hc.1,hcc.1⟩ D M
  have Hz := lz ε ⟨hε.1,hε.2.trans he₂.2⟩ d hd c ⟨hc.1,hcc.1⟩ D M
    (1/8) (by norm_num) K le_rfl Cₗ hZ
  have Hf := H (1/8) (by norm_num) K le_rfl Cₗ hP
  have Hreg := Order.step_regular (η := η) hn hs ho hL' h₁ ha hκ hk' hκb hcp hε' hd' Hz
  have Hrem := rm hbig.2.2.2 hR ⟨hc.1,hcc.2.2⟩ hε' hLe
    ⟨hd.1,hde.trans he₃.1.2⟩ hη Hz
  refine ⟨fun γ h => H γ h K₀ hbig.1 Cₗ hP,?_⟩
  refine ⟨fl hσ hs h₁ hκ hκb hk' hcp hd.1 hε' hF hcₗ (min_le_left ..) D M Hf,?_,
    stab ⟨hc.1,hcc.2.1⟩ hε' hLe' ⟨hd.1,hde.trans he₃.2.1⟩ hη Hz,
    coef hbig.2.2.1 hB hc.1 ⟨hε.1,by linarith [hε'.2]⟩ hLe'
      ⟨hd.1,hde.trans he₃.1.1⟩ hη Hz,Hrem,Hreg,?_⟩
  · intro g m hu k F₀ F₁ R hsup hR'
    obtain ⟨h₁',h₂'⟩ := ex hσ hs hκ hcp hd.1 D g m hu k F₀ F₁ R hsup hR'
    have hp : 0 < R := by linarith
    exact ⟨fun a b => extract_enlarge hbig.2.1 hE hp (h₁' a b),
      fun a b => extract_enlarge hbig.2.1 hE hp (h₂' a b)⟩
  · intro δ u v w hδ hδ' hw
    let b := ENNReal.ofReal (K₀*(L:ℝ)^(-(1-ε)/2)) *
      ENNReal.ofReal (A*d^(3/4-η)) + ENNReal.ofReal (Cₗ*d^(3/4:ℝ))
    refine Order.step_analytic hn hs ho h₁ hκ hk' hκb ha hC hcp hd' hε.1 Hz
      (B := b) (by unfold b; finiteness) u v w hδ hδ' ?_ ?_
    · intro z hz
      have hu : Order.InStepRange n L A A κ c ε d δ η (affineInput u v z) :=
        show z ∈ {z : ℂ | Order.InStepRange n L A A κ c ε d δ η (affineInput u v z)}
          from interior_subset hz
      exact (Hrem δ _ w hδ hδ' hu hw).1.trans (add_le_add
        (mul_le_mul_of_nonneg_left hu.activity zero_le) le_rfl)
    · intro z hz X hx
      have hu : Order.InStepRange n L A A κ c ε d δ η (affineInput u v z) :=
        show z ∈ {z : ℂ | Order.InStepRange n L A A κ c ε d δ η (affineInput u v z)}
          from interior_subset hz
      obtain ⟨k,hk⟩ := (Hreg δ _ w hδ hδ' hu hw).1 X hx
      rw [← hk]
      exact k.smooth

theorem bmsEstimatesOrder9 : BMSEstimatesOrder 9 := bmsEstimatesOrder 9 le_rfl
theorem bmsEstimatesOrder10 : BMSEstimatesOrder 10 := bmsEstimatesOrder 10 (by decide)

theorem bmsEstimates : BMSEstimates :=
  bmsEstimatesOrder_nine_iff.mp bmsEstimatesOrder9

end
end ConformalPhi4.BMS
