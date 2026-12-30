import ConformalQFT.BridgePassJet
import ConformalQFT.BridgeAgree
import ConformalQFT.MeshLocalLimit

/-! Convergence of extraction at varying fields. The six coefficients
and the value and first derivatives of the field stay in a compact ball
on each child, so a constant dominates the polynomial on that child. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (Patch restrict)
open Mesh.Quotient.Ordinary (Counters)
open private Mesh.reads Mesh.reads_limit Mesh.reads_bound Mesh.mixedPoly Mesh.mixedPoly_cont
  from ConformalQFT.MeshLocalLimit
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false

lemma child_limit {L : ℕ} (ho : Odd L) (d : ℝ) {a x : Blk} (hx : up (L := L) x = a)
    {φ : ℕ → Patch {a}} {ψ : Patch {a}} (hφ : Tendsto φ atTop (𝓝 ψ))
    {b : ℕ → Fin 6 → ℂ} {c : Fin 6 → ℂ} (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => ∫ y in cb x, Mesh.mixedPoly L d (b n,Mesh.reads (φ n) ((L:ℝ)⁻¹ • y)))
      atTop (𝓝 (∫ y in cb x, Mesh.mixedPoly L d (c,Mesh.reads ψ ((L:ℝ)⁻¹ • y)))) := by
  have hm (y : E3) (hy : y ∈ cb x) : (L:ℝ)⁻¹ • y ∈ cb a := by
    rw [← hx]
    exact shrink_cb ho x ⟨_,hy,rfl⟩
  have hi (n : ℕ) : IntegrableOn
      (fun y => Mesh.mixedPoly L d (b n,Mesh.reads (φ n) ((L:ℝ)⁻¹ • y))) (cb x) := by
    have hs : Set.MapsTo (fun z : E3 => (L:ℝ)⁻¹ • z) (Flow.FC.cube x.pos)
        (Flow.FC.cube a.pos) := by
      intro y hy
      rw [← hx]
      exact shrink_cube ho x ⟨_,hy,rfl⟩
    have h (m) : ContinuousOn (fun y => fieldTrace (φ n) ⟨a,Finset.mem_singleton_self _⟩
        m ((L:ℝ)⁻¹ • y)) (Flow.FC.cube x.pos) :=
      ((fieldHasTraces (φ n)).1 _ m).1.comp (continuous_const_smul _).continuousOn hs
    exact Limit.poly_integrable (v := fun ν y =>
      (L:ℝ)^(-d-1)*blockPartial (φ n) ν ((L:ℝ)⁻¹ • y))
      (continuousOn_const.mul (h (zeroIndex 2))) (fun ν => continuousOn_const.mul (h _)) (b n)
  obtain ⟨R,_,hR⟩ := Mesh.direction_bounded hφ
  let S := max (‖c‖+1) R
  have hc := Mesh.mixedPoly_cont L d
  obtain ⟨M,hM⟩ := (isCompact_closedBall 0 S).exists_bound_of_continuousOn hc.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun n => (hi n).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [hR,hb.norm.eventually_le_const (lt_add_one _)] with n hn hn'
    filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
    apply hM
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le_max hn' (Mesh.reads_bound hn (hm y hy))
  filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
  exact (hc.tendsto _).comp (hb.prodMk_nhds
    (Mesh.reads_limit hφ (hm y hy) tendsto_const_nhds (fun _ => hm y hy)))

lemma extract_limit {L : ℕ} (ho : Odd L) (d : ℝ) (W : Finset Blk) {l : Blk}
    {φ : ℕ → Patch {l}} {ψ : Patch {l}} (hφ : Tendsto φ atTop (𝓝 ψ))
    {b : ℕ → Finset Blk → Fin 6 → ℂ} {c : Finset Blk → Fin 6 → ℂ}
    (hb : ∀ X, IsPoly L 0 X → ∀ j, Tendsto (fun n => b n X j) atTop (𝓝 (c X j))) :
    Tendsto (fun n => localExtractR L d W (b n) (φ n)) atTop (𝓝 (localExtractR L d W c ψ)) := by
  refine tendsto_finsetSum _ fun X hX => tendsto_finsetSum _ fun x hx => ?_
  exact child_limit ho d (Finset.mem_filter.mp hx).2 hφ
    (b := fun n => b n X) (c := c X) (tendsto_pi_nhds.mpr (hb X (Finset.mem_filter.mp hX).2.1))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) {y : ℕ → A.S.rg.Point} {z : A.S.rg.Point}
    (hy : Tendsto (fun n => A.S.rg.size (y n-z)) atTop (𝓝 0))

lemma extractQ_limit {g : ℕ → ℂ} {b : ℂ} (hg : Tendsto g atTop (𝓝 b)) (W : Finset Blk)
    {l : Blk} {φ : ℕ → Patch {l}} {ψ : Patch {l}} (hφ : Tendsto φ atTop (𝓝 ψ)) :
    Tendsto (fun n => extractQ P.L (scalingDimension ε) J.D.cov (g n) W (φ n)) atTop
      (𝓝 (extractQ P.L (scalingDimension ε) J.D.cov b W ψ)) := by
  have ht := A.trace_bound (X := {l}) (i := l.lev) (by simp)
  have hu : Tendsto (fun n => extractQ P.L (scalingDimension ε) J.D.cov 1 W (φ n)) atTop
      (𝓝 (extractQ P.L (scalingDimension ε) J.D.cov 1 W ψ)) :=
    ((reg_cont (ht.extractQ_regular J.D P.odd.pos 1 W)).tendsto ψ).comp hφ
  simpa only [extractQ,one_pow,one_mul] using (hg.pow 2).mul hu

include hy

lemma vacuum_limit (W : Finset Blk) (l : Blk) :
    Tendsto (fun n => stepF₀ P.L ε J.D.cov J.M.P (A.S.rg.input (y n)) W l) atTop
      (𝓝 (stepF₀ P.L ε J.D.cov J.M.P (A.S.rg.input z) W l)) := by
  unfold stepF₀ extractF₀ wickConstant
  refine Tendsto.add ?_ (tendsto_finsetSum _ fun X hx => tendsto_finsetSum _ fun _ _ => ?_)
  · exact ((((couplings A.S.rg hy).1.const_mul _).pow 2).const_mul 12).mul_const _
  have h := coef_limit A J hy (Finset.mem_filter.mp hx).2.1
  exact ((h 5).add ((h 1).const_mul _)).add ((h 0).const_mul _)

theorem counters : Counters P.L (fun n => layer A J (y n)) (layer A J z) := by
  constructor
  · intro Z hz W hw l hl r hr φ ψ hφ
    have h := (couplings A.S.rg hy).1.const_mul (((P.L:ℝ)^ε : ℝ) : ℂ)
    have hq := extractQ_limit A J (h.comp hr) W (hφ {l})
    let a := fun w => stepRCoef P.L ε J.D.cov J.M.P (A.S.rg.input w)
    have hu := extract_limit P.odd (scalingDimension ε) W (hφ {l})
      (b := fun n => a (y (r n))) (c := a z) (fun X hx j => (coef_limit A J hy hx j).comp hr)
    have hv := (vacuum_limit A J hy W l).comp hr
    exact hv.add ((hq.add hu).sub hv)
  intro l
  exact tendsto_finsetSum _ fun W _ => vacuum_limit A J hy W l

end
end ConformalQFT.Lattice.Bridge.Pass
