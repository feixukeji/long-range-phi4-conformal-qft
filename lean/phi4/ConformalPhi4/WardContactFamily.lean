import ConformalPhi4.WardContactBudget

/-! Simultaneous constants for the contact estimates and the centered
charts. The volume comparison is used on the very same plan. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

def Compared (D : DCutoff) (P : Plan N) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m C B : ℝ)
    (F : Dynamics.Frame A g m C B), 0 < g → EndPoint.Cuts A g m → Frame.Comparison A g m C B F

def ContactFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) : Prop :=
  ∃ U : PairPlan P, ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    Gaps P C B ε ∧ D.RestBound P 10 ε B ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂,
        LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        ∃ F : Dynamics.Frame A g (μc g) C B, F.Context U

theorem LocalSteps.contact_family (u : LocalSteps D P K K₂ J) (h₂ : 0 < K₂)
    (hD : D.Uniform N) (hw : Wide P) (hs : LargeScalar P) (hm : Frame.margin P)
    (hC : D.Compared P) : D.ContactFamily P K K₂ J := by
  have hr := (((u.rows h₂ hD).wick u).frame u hw).scalar hs
  obtain ⟨C,hc,B,hb,_,_,_,_,e,he,h⟩ := hr
  obtain ⟨_,U,hU⟩ := joint_local_steps u h₂
  obtain ⟨ε₀,hε₀,ha⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hU.and ((Frame.room_eventually hm B).and ((D.bulk_spare u.ten u.fourteen).and hC)))
  refine ⟨U,C,hc,B,hb,min e ε₀,lt_min he hε₀,fun ε hε => ?_⟩
  obtain ⟨⟨hready,hsmall,hend,_⟩,hroom,hsp,hcmp⟩ := ha
    (show ε ∈ Ioc 0 ε₀ from ⟨hε.1,hε.2.trans (min_le_right _ _)⟩)
  obtain ⟨h₀,hgaps,_,hstep,hrest,_,_,_,hp,heven,hodd,A,g₁,g₂,μc,hg,hg',hh⟩ :=
    h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  refine ⟨hgaps,hrest,hp,heven,hodd,A,g₁,g₂,μc,hg,hg',fun g ht => ?_⟩
  obtain ⟨_,⟨F⟩,ops,cols,_,cuts⟩ := hh g ht
  exact ⟨ops,cols,F,hcmp A _ _ C B F (hg.trans ht.1) cuts,cuts,hroom,hready,hsmall,
    ⟨K,K₂,ops⟩,hend,hc,hstep,h₀,hsp⟩

/-- A plan supplied externally can come with further estimates without
changing the parameters used in the local steps. -/
def ContactPlans (D : DCutoff) (N : NoiseBasis ρ) (K K₂ : ℝ) : Prop :=
  ∃ κ κ' c A G Gh : ℝ, ∀ᶠ L : ℕ in atTop, Odd L →
    ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
      P.sourceAt ∧ P.atWeight (10+1) ∧ P.atWeight (10+5) ∧ P.K₀ = K ∧
      P.doubleAt (10+4) K₂ ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧ D.Compared P

theorem contacts_of_plans (hD : D.Uniform N) (hk : 0 < K) (hk₂ : 0 < K₂)
    (hp : D.ContactPlans N K K₂) :
    ∃ J > (0:ℝ), ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ ContactFamily D P K K₂ J := by
  obtain ⟨κ,κ',c,A,G,Gh,hp⟩ := hp
  let J := projectionPrice G K
  let W := 5000 * (1 + (1+N.K₁+3*N.K₁^2) * modePrice N.K₁ K)
  have hlim (v : ℝ) : ∀ᶠ L : ℕ in atTop, v < (L:ℝ)^Abstract.η :=
    ((tendsto_rpow_atTop (by norm_num [Abstract.η] : 0 < Abstract.η)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((4096:ℝ)^9))
  obtain ⟨l,hh⟩ := eventually_atTop.mp (hp.and (hl.and
    ((scope_large (modePrice N.K₁ K) (oddPrice c G K) (evenPrice c G K)).and
      ((hlim (2*J)).and (hlim (W*(2*J)))))))
  refine ⟨J,projectionPrice_pos G hk,κ,κ',c,A,G,Gh,max l 3,le_max_right _ _,fun L hL ho => ?_⟩
  obtain ⟨u,hu,hw,hs,hm⟩ := hh L ((le_max_left _ _).trans hL)
  obtain ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,h₀,h₁,h₂,hK,h₃,h₄,h₅,hcmp⟩ := u ho
  have hbig : (4096:ℝ)^9 ≤ P.L := hP.symm ▸ hu
  have hp' := projection_estimate D hbig
  rw [hG,hK] at hp'
  have q : LocalSteps D P K K₂ J :=
    ⟨hbig,hK,by rw [hG],h₄,h₅,h₃,h₀,h₁,h₂,shift_estimate D hbig h₄ hk₂ h₃,hp'⟩
  have hW : Wide P := by unfold Wide; rw [hP,hK,hc,hG]; exact hw
  have hS : LargeScalar P := by unfold LargeScalar; rw [hP,hK,q.price]; exact hs
  have hM : Frame.margin P := by
    unfold Frame.margin Frame.inflation scalarPrice
    rw [hP,hK,q.price]; exact hm
  exact ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,q,hW,hS,markInput q hk₂,hM,
    q.contact_family hk₂ hD hW hS hM hcmp⟩

end
end ConformalPhi4.Flow.FC.DCutoff
