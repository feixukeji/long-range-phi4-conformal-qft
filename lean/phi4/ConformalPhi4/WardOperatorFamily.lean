import ConformalPhi4.WardPrincipalOperator

/-! Choose both principal constants before L, on one autonomous critical family. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling Dynamics
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}

structure LinearSteps (A : D.Dynamics P ε) (g m K K₂ C B : ℝ) : Prop where
  main : A.MainBound g m P.κ K
  double : A.MainBound g m (2*P.κ) K₂
  maps : ∀ k y, ∃ (T : Operators A g m C B k y)
    (U : Principal A g m P.κ K k y), T.main = U.map ∧
      Nonempty (Principal A g m (2*P.κ) K₂ k y)

theorem Dynamics.Critical.linear_steps (H : A.Critical g m)
    (hl : (4096:ℝ)^9 ≤ P.L) (he : P.A*ε ≤ 1) (hK : P.K₀ = K) (hK₂ : 0 < K₂)
    {E G : ℝ} (hd : A.OnShell (2*P.κ) K₂ E G (10+4))
    (hC : 0 < C) (hB : 0 < B) (hf : D.MarkedBound P 10 ε C) (hr : D.RestBound P 10 ε B) :
    LinearSteps A g m K K₂ C B := by
  subst K
  have ha : P.κ ≤ 2*P.κ := by linarith [P.κp]
  have h₁ : A.OnShell P.κ P.K₀ P.CL P.G 0 := A.local_est
  refine ⟨H.main_bound he h₁ le_rfl ha hl,H.main_bound he hd ha le_rfl hl,fun k y => ?_⟩
  obtain ⟨T⟩ := H.operators he hf hr hC hB k y
  obtain ⟨U⟩ := H.principal_operator he h₁ le_rfl ha hl P.kp k y
  exact ⟨T,U,T.main_eq U,H.principal_operator he hd ha le_rfl hl hK₂ k y⟩

theorem operatorFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ),
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.K₀ = K ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧
        P.doubleAt (10+4) K₂ ∧
        ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
          P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
          ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
            0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
              LinearSteps A g (μc g) K K₂ C B ∧
              ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) L n m q ν := by
  obtain ⟨ρ,N,hu⟩ := uniform hD
  obtain ⟨K,hK,K₂,hK₂,_,_,hp⟩ := ward_plans_uniform 10 H N
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hp.and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4096^8 * 4096))))
  refine ⟨ρ,N,K,hK,K₂,hK₂,max l 3,le_max_right _ _,fun L hL ho => ?_⟩
  obtain ⟨hplan,hlarge⟩ := hl L ((le_max_left _ _).trans hL)
  obtain ⟨P,hP,hPK,hd,hp,hq,_⟩ := hplan ho
  have hlarge' : (4096:ℝ)^9 ≤ P.L := by rw [hP,pow_succ]; exact hlarge
  obtain ⟨C,hC,hf⟩ := D.marked_bound hp hq
  obtain ⟨B,hB,hr⟩ := D.rest_bound hp hq
  refine ⟨P,hP,hPK,hp,hq,hd,C,hC,B,hB,?_⟩
  obtain ⟨E,_,_,_,_,_,_,_,e,he,hd⟩ := hd
  have hA := P.Ap
  have hcut : 0 < min e (1/P.A) := lt_min he (by positivity)
  obtain ⟨ε₀,hε₀,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((hu.dynamics P).and (hf.and
    (hr.and (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hcut)))))
  refine ⟨ε₀,hε₀,fun ε hε => ?_⟩
  obtain ⟨⟨A⟩,h₁,h₂,ht⟩ := h hε
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht
  have ha : P.A*ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hA).mp ht₂
  obtain ⟨⟨G,hG⟩,_⟩ := hd ε ⟨hε.1,ht₁⟩ _ A.S.range A.J.D A.J.M
  obtain ⟨g₁,g₂,μc,hg₁,hg₂,hc⟩ := A.interval
  refine ⟨ha,h₁,h₂,A,g₁,g₂,μc,hg₁,hg₂,fun g hg => ⟨hc g hg,?_,
    D.existsUnique_cut _ ho.pos (hg₁.trans hg.1) _⟩⟩
  exact (hc g hg).linear_steps hlarge' ha hPK hK₂ (E := E) (G := G) hG hC hB h₁ h₂

end
end ConformalPhi4.Flow.FC.DCutoff
