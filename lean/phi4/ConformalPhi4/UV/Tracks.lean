import ConformalPhi4.UV.StepError
import ConformalPhi4.UV.Prefix.Tuned

/-! 同一方案 P 下的两条轨道。归一化参考侧可直接使用定理 D
的周期展开。记录场空间相等的证明以传输完整的余项范数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Transport
variable {s r : RG}

def shell (h : s = r) (J : s.Shell) : r.Shell := h ▸ J
def point (h : s = r) (u : s.Point) : r.Point := h ▸ u

theorem data (h : s = r) (J : s.Shell) :
    (shell h J).D.Γ = J.D.Γ ∧ (shell h J).D.C = J.D.C ∧ (shell h J).D.Cp = J.D.Cp ∧
    (shell h J).av = J.av := by
  subst r; exact ⟨rfl,rfl,rfl,rfl⟩

theorem size (h : s = r) (u : s.Point) : r.size (point h u) = s.size u := by
  subst r; rfl

theorem step (h : s = r) (J : s.Shell) (u : s.Point) :
    point h (J.flow.f u) = (shell h J).flow.f (point h u) := by
  subst r; rfl

end Transport

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
    {ε g m : ℝ} {t : ℝ → ℝ} {O : Orbit P ε} {A : D.Dynamics P ε}

def Tracks (O : Orbit P ε) (A : D.Dynamics P ε) (g m : ℝ) :=
  ∃ h : A.S.rg = O.S.rg,
    Tendsto (fun k => O.S.rg.size (O.u k - Transport.point h (A.path g m k))) atTop (𝓝 0)

theorem track_path (h : A.S.rg = O.S.rg) (hc : A.Critical g m) :
    Path O (Transport.shell h A.J) (fun k => Transport.point h (A.path g m k)) := by
  constructor
  · intro k; rw [Transport.size]; exact hc.1 k
  intro k
  dsimp only
  rw [Dynamics.path,Function.iterate_succ_apply',Transport.step]
  rfl

theorem same_rg (hc : O.S.gbar = D.center P.L ε) (A : D.Dynamics P ε) :
    A.S.rg = O.S.rg := by
  unfold Scale.rg Stage.rg
  congr 1
  exact hc.symm

theorem reference_reindex (ht : 0 < t ε) (hg : O.S.D.g = t ε • D.bump)
    (A : (bump D (t ε) ht).Dynamics P ε) (h : A.S.rg = O.S.rg) :
    ReferenceShell O (bump D (t ε) ht) (Transport.shell h A.J) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Transport.data h A.J
  refine ⟨?_,?_,?_,center_eq O.S ht hg,?_⟩
  · rw [h₁]; exact A.gamma
  · rw [h₂]; exact A.wick
  · rw [h₃,h₂,A.next]
  let E := bump D (t ε) ht
  have he : (E.shell : E3 → ℝ) = Cov141.cv volume (O.S.D.g : E3 → ℝ) := by
    funext x; rw [hg,DCutoff.shell,cvl_apply E.bump_compact]; rfl
  rw [h₄,A.coef,refA,refCoef,O.S.M.delta,
    show 2*scalingDimension ε = (3-ε)/2 by unfold scalingDimension; ring,he]

theorem BulkEstimate.tracks (hb : BulkEstimate D t P) (hp : ComparisonPlan P) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (O : Orbit P e), O.S.D.g = t e • D.bump →
      O.Ten ∧ ∀ (ht : 0 < t e) (A : (bump D (t e) ht).Dynamics P e) (g m : ℝ),
        A.Critical g m → Tracks O A g m := by
  filter_upwards [hb,hp.orbit] with e h hh O hg
  refine ⟨hh O,fun ht A g m hc => ?_⟩
  have he := same_rg (center_eq O.S ht hg) A
  have hJ := reference_reindex ht hg A he
  have ht' := (h O hg (hh O) ht _ hJ).step hJ hg
  exact ⟨he,hJ.approaches A.small ht' _ (track_path he hc)⟩

theorem Matched.dynamics (h : Matched D t N) (P : Plan N) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ht : 0 < t ε, Nonempty ((bump D (t ε) ht).Dynamics P ε) := by
  obtain ⟨e,he,hs⟩ := exists_small P.L (max (4*P.K) P.C) P.C P.L1.le
  filter_upwards [P.eventually_small,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he)]
    with ε hε ht hp
  let S : (bump D (t ε) hp).Scale P ε := ⟨h.2 ε hε.range hp,hε⟩
  obtain ⟨J,hΓ,hC,hCp,hj⟩ := S.shell
  exact ⟨⟨S,J,hΓ,hC,hCp,hj,hs ε hε.range.1 ht⟩⟩

end
end ConformalPhi4.Flow.FC.UV
