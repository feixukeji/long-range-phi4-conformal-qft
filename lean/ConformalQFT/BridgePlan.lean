import ConformalQFT.BridgeBasis
import ConformalQFT.BridgeSlice
import ConformalPhi4.Volume.Plans
import ConformalPhi4.BMS.Estimates

/-! Selection of common parameters for both autonomous maps. The
lattice limit uses twice the radius coefficient of the reference map.
This reserves room for the small change of quartic centre. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS
open Volume (Boosted)
open private Volume.large_steps from ConformalPhi4.Volume.Plans
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ}

def Wide (P : Plan N) :=
  ∀ ε ∈ Ioc 0 P.emax, ∀ g ∈ Ioc 0 (P.A*ε),
    ∀ (D : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw D),
    LocalEstimates N.K₁ P.K₀ P.Kv P.CL P.A P.κ P.κ' (2*P.c) (1/8) P.G
      6 P.L (by decide) ε g 0 D M ∧
    StepEstimates N.K₁ P.K₀ P.CL P.A P.κ P.κ' (2*P.c) P.cL P.es P.er
      6 P.L (by decide) P.odd ε g 0 ηB D M

theorem plans (N : NoiseBasis ρ) {W : ℝ} (hW : 0 < W) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.c = c ∧
      W ≤ 1/4*P.cw ∧ Wide P ∧ Boosted P 27 ∧ Boosted P 81 := by
  obtain ⟨V,hV,hv⟩ := bmsEstimates.estimates N.K₁ N.kp
  let cw := 8*V+4*W
  have hw : 0 < cw := by unfold cw; positivity
  let A := max N.hi (max (2*cw) (2/N.lo^(3:ℝ)))
  have hp : 0 < A := N.hi_pos.trans_le (le_max_left ..)
  have ha (p : ℝ) (h : p ∈ Icc (0:ℝ) 3) : 2 ≤ A * N.lo ^ p := by
    have h3 : 2/N.lo^(3:ℝ) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos N.lo_pos _)).mp h3).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge N.lo_pos
        (min_le_left _ _) h.2) hp.le)
  obtain ⟨M,hM,hκ⟩ := hv 6 (by decide) A hp
  refine ⟨M/81,by positivity,fun κ hk => ?_⟩
  have hk₀ := hk.1
  have hm : 81*κ ≤ M := by linarith [hk.2]
  obtain ⟨a,ha',_,fa⟩ := hκ κ ⟨hk₀,by linarith⟩
  obtain ⟨b,hb,_,fb⟩ := hκ (κ/2) ⟨by linarith,by linarith⟩
  obtain ⟨d,hd,_,fd⟩ := hκ (27*κ) ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,_,ft⟩ := hκ (81*κ) ⟨by linarith,hm⟩
  let k := min (min a b) (min (d/27) (t/81))
  have hkp : 0 < k := by unfold k; positivity
  have ha₁ : k ≤ a := (min_le_left ..).trans (min_le_left ..)
  have hb₁ : k ≤ b := (min_le_left ..).trans (min_le_right ..)
  have hd₁ : k ≤ d/27 := (min_le_right ..).trans (min_le_left ..)
  have ht₁ : k ≤ t/81 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c₁,h₁,f₁⟩ := fa k ⟨hkp,ha₁⟩
  obtain ⟨c₂,h₂,f₂⟩ := fb k ⟨hkp,hb₁⟩
  obtain ⟨c₃,h₃,f₃⟩ := fd (27*k) ⟨by positivity,by linarith⟩
  obtain ⟨c₄,h₄,f₄⟩ := ft (81*k) ⟨by positivity,by linarith⟩
  refine ⟨min (min (c₁/2) c₂) (min c₃ c₄),by positivity,fun c hc => ?_⟩
  obtain ⟨hc₁,hc₂⟩ := le_min_iff.mp hc.2
  obtain ⟨hc₃,hc₄⟩ := le_min_iff.mp hc₂
  obtain ⟨hc₁,hc₂⟩ := le_min_iff.mp hc₁
  have hcp := hc.1
  obtain ⟨K,hK,G,_,hG⟩ := f₁ c (2*c) hcp (by linarith) (by linarith)
  obtain ⟨K',_,G',hp',hG'⟩ := f₂ c c hcp le_rfl hc₂
  obtain ⟨K₃,_,G₃,_,hG₃⟩ := f₃ c c hcp le_rfl hc₃
  obtain ⟨K₄,_,G₄,_,hG₄⟩ := f₄ c c hcp le_rfl hc₄
  obtain ⟨m,_,f⟩ := hG 0
  obtain ⟨n,_,f'⟩ := hG' 0
  obtain ⟨m₃,_,f₃'⟩ := hG₃ 0
  obtain ⟨m₄,_,f₄'⟩ := hG₄ 0
  have hbig := Volume.large_steps (max m n) K
    (insertCost c (G' (1/8))) ((2 * (1 + ∫ y : R3, |ρ.toFun y|)) ^ 5)
  filter_upwards [hbig,eventually_ge_atTop m₃,eventually_ge_atTop m₄] with L hL' hl₃ hl₄ hL
  obtain ⟨hmn,hlarge,hLK,hlin,hins,hreg⟩ := hL'
  obtain ⟨CL,hCL,cL,hcL,es,_,er,_,F⟩ := f L hL (max_le_iff.mp hmn).1
  obtain ⟨CL',_,_,_,_,_,_,_,F'⟩ := f' L hL (max_le_iff.mp hmn).2
  have hη : ηB ∈ Icc (0:ℝ) (3/16) := by constructor <;> norm_num [ηB]
  obtain ⟨e,he,_,_,hq,E⟩ := F ηB hη
  obtain ⟨e',he',_,_,_,E'⟩ := F' ηB hη
  let P : Plan N := ⟨A,κ,k,c,V,cw,K,G (1/8),G' (1/8),L,hL,CL,cL,es,er,min e e',
    hp,hk₀,hkp,hcp,hV,hw,hK,hp' _ (by norm_num),hCL,hcL,lt_min he he',
    le_max_left _ _,ha,(le_max_left _ _).trans (le_max_right _ _),
    by unfold cw; linarith,hlarge,hLK,hlin,hins,hreg,
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (L:ℝ)) (min_le_left _ _)).trans hq,
    fun ε hε g hg D M => by
      have h := E ε ⟨hε.1,hε.2.trans (min_le_left ..)⟩ g hg c ⟨le_rfl,by linarith⟩ D M
      have h' := E' ε ⟨hε.1,hε.2.trans (min_le_right ..)⟩ g hg c ⟨le_rfl,le_rfl⟩ D M
      exact ⟨h.1 _ (by norm_num),h.2,K',CL',h'.1 _ (by norm_num)⟩⟩
  refine ⟨P,rfl,rfl,rfl,show W ≤ 1/4*cw by unfold cw; linarith,?_,?_,?_⟩
  · intro ε hε g hg D U
    have h := E ε ⟨hε.1,hε.2.trans (min_le_left e e')⟩ g hg (2*c) ⟨by linarith,le_rfl⟩ D U
    exact ⟨h.1 _ (by norm_num : (0:ℝ) < 1/8),h.2⟩
  · obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := f₃' L hL hl₃
    obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
    exact ⟨K₃,B,G₃ (1/8),ep,hep,fun ε hε g hg D M =>
      (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)⟩
  obtain ⟨B,_,_,_,_,_,_,_,E₁⟩ := f₄' L hL hl₄
  obtain ⟨ep,hep,_,_,_,E₂⟩ := E₁ ηB hη
  exact ⟨K₄,B,G₄ (1/8),ep,hep,fun ε hε g hg D M =>
    (E₂ ε hε g hg c ⟨le_rfl,le_rfl⟩ D M).1 _ (by norm_num)⟩

end
end ConformalQFT.Lattice.Bridge
