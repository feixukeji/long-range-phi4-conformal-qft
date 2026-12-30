import ConformalPhi4.Limit.PeriodTerm

/-! 有限体积带根的读数收敛。每个固定坐标上的标记沿整条直线最终相同，
洞比值的喷射逐坐标取极限，再用有限支集逼近取和。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Jet Classical Cluster
local instance (priority := high) sumSiteEq (a : ℕ) : DecidableEq (Site a) := Classical.typeDecidableEq _
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B X : Finset Blk}
  {u : Sm} {n : ℕ} {w : Volume.Sequence} {k : Data A}

def markLine (A : D.Dynamics P ε) (k : Data A) (X : Finset Blk) (u : Sm) (t : ℝ) :=
  evalData A k X (t • u)

def lastTerm (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (k : Data A)
    (u : Sm) (j : Fin 3) (X : Finset Blk) :=
  if Level X then jetTimes (fun l => component l (markLine A k X u)) (jetLimit A g μ n u X) j
  else 0

def lastRead (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (k : Data A) (u : Sm) (j : Fin 3) :=
  ∑' X, lastTerm A g μ n k u j X

lemma lift_periodic (hu : CompactPath u) (q : ℕ) (t : ℝ) :
    t • liftedDir hu q ∈ periodicSet ↑(q+3:ℕ) :=
  fun x z => congrArg (t * ·) (wrap_periodic hu x z)

omit [NeZero P.L] in
lemma line_eventually (hw : Fits A B w k) (hu : CompactPath u) (hx : Level X) :
    ∀ᶠ q in atTop, (fun t : ℝ => w (q+3) (project (q+3) X) (t • liftedDir hu q)) = markLine A k X u := by
  have hq : Tendsto (fun q : ℕ => q+3) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_id
  filter_upwards [hq.eventually (hw.localEq _ hx),wrap_restrict hu X A.S.rg.σ A.S.rg.hσ] with q h h'
  funext t
  rw [h _ (lift_periodic hu q t),markLine,evalData,evalData,map_smul,map_smul,h']

lemma term_tendsto (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (hw : Fits A B w k)
    (hu : CompactPath u) (hr : ∀ b, C2 b u ≤ A.S.rg.t) (j : Fin 3) (hx : Level X) :
    Tendsto (fun q => component j (pathTerm A g μ n (liftedDir hu q) (w (q+3)) (project (q+3) X)))
      atTop (𝓝 (lastTerm A g μ n k u j X)) := by
  have hv := wrap_direction hu hr
  have hlim := tendsto_pi_nhds.mpr
    (terminal_derivative_limit room hc n hx hr hv (fun l _ => wrap_agree hu l.pos))
  let p := fun i => component i (markLine A k X u)
  have he := tendsto_pi_nhds.mp (continuous_times.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := p)).prodMk_nhds hlim)) j
  rw [lastTerm,if_pos hx]
  obtain ⟨_,_,hb,_⟩ := hw.limit
  refine he.congr' ?_
  filter_upwards [hv,hb,line_eventually hw hu hx,eventually_ge_atTop 26] with q hq hq' hl h26
  have hm := mark_jet room hq' hq (project (q+3) X)
  have hr' := (terminal_jet room hc n (by omega) hq (project (q+3) X)).1
  have h := congrFun (component_mul hm hr') j
  rw [hl] at h
  exact h.symm

set_option maxHeartbeats 600000 in
theorem series_limit (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (hw : Fits A B w k)
    (hu : CompactPath u) (hr : ∀ b, C2 b u ≤ A.S.rg.t) (j : Fin 3) :
    Summable (lastTerm A g μ n k u j) ∧
    (∀ᶠ q in atTop, D2at (seriesPath A g μ n q w hu) 0) ∧
    Tendsto (fun q => component j (seriesPath A g μ n q w hu)) atTop
      (𝓝 (lastRead A g μ n k u j)) := by
  obtain ⟨b,y,hb,hy⟩ := hw.limit
  let F := fun q (Y : Finset (Site (q+3))) =>
    pathTerm A g μ n (liftedDir hu q) (w (q+3)) Y
  have ht : ∀ᶠ q in atTop, (∀ Y, D2at (F q Y) 0) ∧
      (∑ Y, 2^Y.card * ‖component j (F q Y)‖) ≤ 2*b := by
    filter_upwards [hb,hy.atRoot,wrap_direction hu hr,eventually_ge_atTop 26]
      with q h h' hv hq using pathTerm_bound room hc n (by omega) hv h h' j
  have he := tight_sum Level (fun q => project (q+3)) (fun _ Y => Y.card)
    (fun q Y => component j (F q Y)) (lastTerm A g μ n k u j) eventually_project_inj
    (fun X hx => term_tendsto room hc n hw hu hr j hx)
    (fun X hx => by rw [lastTerm,if_neg hx]) (ht.mono fun q h => h.2)
  have h := he (fun d => by
    obtain ⟨r,hr⟩ := (window_eventually (X := {y}) (by simpa using hy.lev)).exists
    let s := r+2*d+2
    refine ⟨(Volume.window s).powerset,fun X hx x hm => window_lev _ x (mem_powerset.mp hx hm),?_⟩
    filter_upwards [hy.atRoot,hb,eventually_ge_atTop (2*s)] with q hq hs hq' Y hY hd
    have hn : w (q+3) Y ≠ 0 := fun hzero => hY (pathTerm_zero A g μ n _ hzero j)
    have hv : Conn Adj Y := by_contra fun h => hn (hs.2.1 Y h)
    have hm : residue (q+3) y ∈ Y := by_contra fun h => hn (hq Y h)
    obtain ⟨X,hX,e⟩ := short_window (singleton_subset_iff.mp hr) (s := s)
      (by unfold s; omega) (by omega) hv hm
    subst Y; exact @mem_image_of_mem _ _ (Classical.typeDecidableEq _) _ _ _ hX)
  exact ⟨h.1,ht.mono (fun q hq => D2at.sum univ (fun Y _ => hq.1 Y)),
    h.2.congr' (ht.mono fun q hq => (component_sum univ (fun Y _ => hq.1 Y) j).symm)⟩

end
end ConformalPhi4.Limit
