import ConformalPhi4.UV.Autonomous

/-! §8 的自治比较对象与磨光轨道在同一个 RG.Point 中。
九阶输入已经由原有调谐得到，额外一阶由 TenOrbit 提供。 -/
open MeasureTheory Set Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {D : DCutoff} {t : ℝ → ℝ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε : ℝ} {O : Orbit P ε}

/-- 自治壳使用同一归一化白噪声核，且无 Wick 常数漂移。 -/
structure ReferenceShell (O : Orbit P ε) (D : DCutoff) (J : O.S.rg.Shell) : Prop where
  gamma : (J.D.Γ : E3 → ℝ) = fun x => D.P (scalingDimension ε) (P.L:ℝ)⁻¹ 1 (euclid x)
  wick : (J.D.C : E3 → ℝ) = fun x => D.P (scalingDimension ε) 0 1 (euclid x)
  same : J.D.Cp = J.D.C
  center : O.S.gbar = D.center P.L ε
  coef : J.av = refCoef O.S.D P.L

theorem Matched.reference (h : Matched D t N) (O : Orbit P ε)
    (hg : O.S.D.g = t ε • D.bump) (ht : 0 < t ε) :
    ∃ J, ReferenceShell O (bump D (t ε) ht) J := by
  let E := bump D (t ε) ht
  obtain ⟨C,hΓ,hC,hCp,⟨M⟩⟩ := (h.2 ε O.S.sm.range ht).data P.L P.odd.pos ε ⟨O.S.sm.range.1.le,O.S.sm.range.2⟩
  obtain ⟨hl,hs,_⟩ := P.est ε ⟨O.S.sm.range.1,O.S.sm.bms⟩ _ O.S.coupling_range C M
  obtain ⟨v,hv,hb⟩ := hl.vBound
  let J : O.S.rg.Shell := ⟨C,M,v,hv,hb.trans P.vbound,hs⟩
  refine ⟨J,hΓ,hC,hCp,center_eq O.S ht hg,?_⟩
  have heq : E.bump = O.S.D.g := by rw [hg]; rfl
  have hd (x : E3) : (C.C : E3 → ℝ) x =
      Cov141.PU (2*O.S.D.Δ) (Cov141.cv volume (O.S.D.g : E3 → ℝ)) 0 1 x := by
    rw [hC,DCutoff.P,O.S.M.delta,← heq]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hu (y) : E.u (euclid y) = Cov141.cv volume (E.bump : E3 → ℝ) y := by
      rw [← E.shell_eq,DCutoff.shell,cvl_apply E.bump_compact]; rfl
    rw [← map_smul euclid,hu]
  change 36 * (∫ y : E3, ((P.L:ℝ)^(2*scalingDimension ε) *
    (C.C : E3 → ℝ) ((P.L:ℝ) • y))^2 - (C.Cp : E3 → ℝ) y ^ 2) = _
  rw [hCp,← O.S.M.delta]
  simp_rw [hd]; rfl

variable {J : O.S.rg.Shell}

theorem ReferenceShell.budget (h : ReferenceShell O D J) :
    O.S.rg.Budget J.av P.cap P.K P.C := by rw [h.coef]; exact O.S.budget

def Path (O : Orbit P ε) (J : O.S.rg.Shell) (u : ℕ → O.S.rg.Point) :=
  (∀ k, O.S.rg.size (u k) ≤ 1/4) ∧ ∀ k, u (k+1) = J.flow.f (u k)

theorem ReferenceShell.exists_path (h : ReferenceShell O D J) :
    ∃ m : ℝ, Path O J (fun k => J.flow.f^[k] (0,m,0,0)) := by
  have bk := RG.concreteBK (fun _ => J) h.budget (fun k => by
    rw [sub_self,abs_zero]; exact mul_nonneg O.S.scales.Dn (O.S.rg.decay_unit k).1)
  obtain ⟨m,hm,_⟩ := lemma_14_3_a bk P.large O.S.sm.orb
    (show |(0:ℝ)| ≤ 1/32 * O.S.rg.a by rw [abs_zero]; exact mul_nonneg (by norm_num) O.S.rg.ap.le)
  refine ⟨m,fun k => ?_,fun k => Function.iterate_succ_apply' _ _ _⟩
  have eq (k) : NonAuto.orb (fun _ => J.flow.f) (0,m,0,0) k =
      J.flow.f^[k] (0,m,0,0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [NonAuto.orb,ih,Function.iterate_succ_apply']
  dsimp only
  rw [← eq]
  exact hm k

/-- 只需比较实际十阶输入，容许常数依赖于固定 ε。 -/
def StepComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∃ C : ℝ, ∀ k, O.S.rg.size ((O.J k).flow.f (O.u k) - J.flow.f (O.u k)) ≤
    C * O.S.rg.decay k

def Approaches (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∀ u, Path O J u → Tendsto (fun k => O.S.rg.size (O.u k - u k)) atTop (𝓝 0)

theorem ReferenceShell.approaches (h : ReferenceShell O D J)
    (hs : Small P.L ε (max (4*P.K) P.C) P.C) (hc : StepComparison O J) : Approaches O J := by
  obtain ⟨C,hc⟩ := hc
  rintro u ⟨hb,hu⟩
  exact lemma_14_3_b (J.autonomous_bounds h.budget) hs P.large (u := O.u)
    O.crit.box hb hu (C := C) hc

theorem trajectories (hp : ComparisonPlan P) (hm : Matched D t N) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, O.S.D.g = t ε • D.bump →
      ∀ ht : 0 < t ε, O.Ten ∧ ∃ J, ReferenceShell O (bump D (t ε) ht) J ∧
        (∃ u, Path O J u) ∧ (StepComparison O J → Approaches O J) := by
  obtain ⟨e,he,h⟩ := exists_small P.L (max (4*P.K) P.C) P.C P.L1.le
  filter_upwards [hp.orbit,Ioc_mem_nhdsGT he] with ε ho hε
  intro O hg ht
  obtain ⟨J,hJ⟩ := hm.reference O hg ht
  obtain ⟨m,hu⟩ := hJ.exists_path
  exact ⟨ho O,J,hJ,⟨_,hu⟩,hJ.approaches (h ε hε.1 hε.2)⟩

end
end ConformalPhi4.Flow.FC.UV
